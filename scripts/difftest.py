#!/usr/bin/env python3
"""Differential testing of the Lean implementation against mike_rs.

Both implementations are driven through the same line protocol (see
MikeVerification/Test/DiffMain.lean):

    kg <level> <raw_hex>          ->  kg ok <sk_hex> <pk_hex>
    ss <level> <sk_hex> <pk_hex>  ->  ss ok <secret_hex> | ss err [reason]

Usage:
    python3 scripts/difftest.py --lean .lake/build/bin/mike_diff \
        --rust PATH/TO/mike_diff_rs [--rigorous] [--levels I III V] [--pairs 10] [--seed 1]

For RigorousMIKE, pass --rigorous and a Rust driver built with
`--features conservative_parameters`.

Test classes, per level:
  * honest:      random raw secrets for A and B; KeyGen on both sides, then SharedSecret in
                 both directions; outputs must be identical across implementations and the
                 two directions must agree;
  * edge-sk:     raw secrets 00…00 and ff…ff;
  * adversarial: public keys that an honest party never produces (random bytes, A in F_p,
                 singular A = ±2, non-canonical encodings, wrong lengths, the other Montgomery
                 coefficients -A, conj(A), -conj(A) of an honest curve, random A).
A case passes when both implementations accept with the same output or both reject.
"""
import argparse
import random
import subprocess
import sys
from collections import Counter

FAST = {"I": (633, 308, 228), "III": (593, 474, 340), "V": (317, 628, 452)}
RIGOROUS = {"I": (117, 374, 372), "III": (77, 566, 564), "V": (41, 758, 756)}


class Level:
    def __init__(self, name, c, f, e):
        self.name, self.e = name, e
        self.p = c * 2**f - 1
        self.enc = (self.p.bit_length() + 7) // 8
        self.skl = (e + 7) // 8

    def pk(self, re, im):
        return (re.to_bytes(self.enc, "little") + im.to_bytes(self.enc, "little")).hex()

    def unpk(self, h):
        b = bytes.fromhex(h)
        return (int.from_bytes(b[: self.enc], "little"), int.from_bytes(b[self.enc :], "little"))


def run(cmd, lines):
    out = subprocess.run(cmd, input="\n".join(lines) + "\n", capture_output=True, text=True,
                         check=True).stdout.splitlines()
    assert len(out) == len(lines), (cmd, len(out), len(lines))
    return out


def norm(resp):
    """'ss err NonCanonicalPublicKey' and 'ss err' compare equal; keep the reason apart."""
    w = resp.split()
    if w[:2] == ["ss", "err"]:
        return "ss err", " ".join(w[2:]) or None
    return resp, None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", required=True)
    ap.add_argument("--rust", required=True)
    ap.add_argument("--rigorous", action="store_true")
    ap.add_argument("--levels", nargs="+", default=["I", "III", "V"])
    ap.add_argument("--pairs", type=int, default=10)
    ap.add_argument("--seed", type=int, default=1)
    args = ap.parse_args()
    rnd = random.Random(args.seed)
    params = RIGOROUS if args.rigorous else FAST
    lean_cmd = [args.lean] + (["--rigorous"] if args.rigorous else [])
    rust_cmd = [args.rust]

    failures, stats = [], Counter()
    for name in args.levels:
        L = Level(name, *params[name])
        raws = [rnd.randbytes(L.skl) for _ in range(2 * args.pairs)]
        raws += [bytes(L.skl), b"\xff" * L.skl]
        kg = [f"kg {name} {r.hex()}" for r in raws]
        kl, kr = run(lean_cmd, kg), run(rust_cmd, kg)
        keys = []
        for q, a, b in zip(kg, kl, kr):
            stats["kg"] += 1
            if a != b:
                failures.append((q, a, b))
            _, _, sk, pk = b.split()
            keys.append((sk, pk))

        # shared secrets: honest pairs both ways, edge keys against an honest key
        ss = []
        for i in range(args.pairs):
            (ska, pka), (skb, pkb) = keys[2 * i], keys[2 * i + 1]
            ss += [("honest", f"ss {name} {ska} {pkb}"), ("honest", f"ss {name} {skb} {pka}")]
        for sk, pk in keys[-2:]:
            ss += [("edge-sk", f"ss {name} {sk} {keys[0][1]}"),
                   ("edge-sk", f"ss {name} {keys[0][0]} {pk}")]

        # adversarial public keys, each used with an honest secret key
        sk0, pk0 = keys[0]
        re, im = L.unpk(pk0)
        p = L.p
        adv = {
            "random-bytes": rnd.randbytes(2 * L.enc).hex(),
            "A-in-Fp": L.pk(re, 0),
            "A=2": L.pk(2, 0),
            "A=-2": L.pk(p - 2, 0),
            "A=2+0i-ish": L.pk(2, 1),
            "zero": L.pk(0, 0),
            "neg-A": L.pk((-re) % p, (-im) % p),
            "conj-A": L.pk(re, (-im) % p),
            "neg-conj-A": L.pk((-re) % p, im),
            "random-A": L.pk(rnd.randrange(p), rnd.randrange(1, p)),
            "truncated": pk0[:-2],
            "extended": pk0 + "00",
            "empty": "",
        }
        if re + p < 256**L.enc:
            adv["re+p (non-canonical)"] = L.pk(re + p, im)
        if im + p < 256**L.enc:
            adv["im+p (non-canonical)"] = L.pk(re, im + p)
        for tag, pk in adv.items():
            # "-" stands for the empty byte string (an empty token would be dropped)
            ss.append((f"adv:{tag}", f"ss {name} {sk0} {pk or '-'}"))

        sl = run(lean_cmd, [q for _, q in ss])
        sr = run(rust_cmd, [q for _, q in ss])
        for (tag, q), a, b in zip(ss, sl, sr):
            stats[tag.split(":")[0]] += 1
            (na, _), (nb, why) = norm(a), norm(b)
            stats[f"{tag} lean={na.split()[1]} rust={nb.split()[1]}{' ' + why if why else ''}"] += 0
            if na != nb:
                failures.append((f"[{tag}] {q[:60]}…", a, b))
        # honest directions agree
        for i in range(args.pairs):
            if sl[2 * i] != sl[2 * i + 1]:
                failures.append((f"[honest symmetry, lean] pair {i}", sl[2 * i], sl[2 * i + 1]))
        print(f"level {name}: {len(kg)} keygen, {len(ss)} shared-secret cases", flush=True)
        for (tag, q), a, b in zip(ss, sl, sr):
            if tag.startswith("adv"):
                print(f"   {tag:28s} lean: {a[:20]:20s}  rust: {b[:40]}")

    print("\ncounts:", {k: v for k, v in stats.items() if v})
    if failures:
        print(f"\n{len(failures)} DIFFERENCES:")
        for q, a, b in failures:
            print(f" {q}\n   lean: {a}\n   rust: {b}")
        sys.exit(1)
    print("\nno differences")


if __name__ == "__main__":
    main()
