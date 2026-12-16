//! Line-oriented driver for differential testing of mike_rs.
//!
//! Input lines (hex is lowercase, no prefix):
//!   kg <level> <raw_hex>         raw bytes are fed to keygen as the RNG output (then clamped)
//!   ss <level> <sk_hex> <pk_hex> shared secret of sk with the public key bytes
//! Output, one line per input:
//!   kg ok <sk_hex> <pk_hex>
//!   ss ok <secret_hex> | ss err <ErrorName>
use mike_rs::mike::{MIKE_I, MIKE_III, MIKE_V};
use rand_core::{CryptoRng, RngCore};
use std::io::{self, BufRead, Write};

struct FixedRng { bytes: Vec<u8>, pos: usize }
impl RngCore for FixedRng {
    fn next_u32(&mut self) -> u32 { unimplemented!() }
    fn next_u64(&mut self) -> u64 { unimplemented!() }
    fn fill_bytes(&mut self, dst: &mut [u8]) {
        for b in dst.iter_mut() {
            *b = self.bytes[self.pos];
            self.pos += 1;
        }
    }
}
impl CryptoRng for FixedRng {}

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

macro_rules! level {
    ($inst:expr, $cmd:expr, $args:expr) => {{
        let inst = $inst;
        match $cmd {
            "kg" => {
                let mut rng = FixedRng { bytes: unhex($args[0]), pos: 0 };
                let (pk, sk) = inst.keygen(&mut rng).unwrap();
                format!("kg ok {} {}", hex(&sk.encode()), hex(pk.encode().as_ref()))
            }
            "ss" => {
                let skb = unhex($args[0]);
                // Use keygen with the clamped bytes to build the private key object.
                let mut rng = FixedRng { bytes: skb, pos: 0 };
                let (_, sk) = inst.keygen(&mut rng).unwrap();
                match mike_rs::mike::MikePublicKey::decode(&unhex($args[1]))
                    .and_then(|pk| sk.shared_secret(&pk))
                {
                    Ok(s) => format!("ss ok {}", hex(&s)),
                    Err(e) => format!("ss err {e:?}"),
                }
            }
            _ => panic!("bad command"),
        }
    }};
}

fn main() {
    let stdin = io::stdin();
    let mut out = io::stdout().lock();
    for line in stdin.lock().lines() {
        let line = line.unwrap();
        let w: Vec<&str> = line.split_whitespace().collect();
        if w.is_empty() { continue; }
        let (cmd, lvl, args) = (w[0], w[1], &w[2..]);
        let r = match lvl {
            "I" => level!(MIKE_I, cmd, args),
            "III" => level!(MIKE_III, cmd, args),
            "V" => level!(MIKE_V, cmd, args),
            _ => panic!("bad level"),
        };
        writeln!(out, "{r}").unwrap();
        out.flush().unwrap();
    }
}
