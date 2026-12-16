import MikeVerification.Impl.Mike
import MikeVerification.Impl.DRBG

/-!
# Known-answer tests

`#guard` checks of `MikeVerification.Impl.Mike` against the known-answer tests shipped with the
reference implementation (`mike_py/tests/test_data.json`, shared with `mike_rs` / `mike_c`), for
all six parameter sets of §4.5. For each set and each party we check

* the seeds: the DRBG (`Impl.DRBG`) seeded with `0x00⁴⁸` (Alice) and `0x01⁴⁸` (Bob) yields
  the secret keys of the vector, as `keygen_seeded` in `mike_rs`;
* `KeyGen`: the secret key bytes decode to a scalar `x ≡ 3 mod 8` that re-encodes to the same
  bytes, and `x` yields the expected public key;
* `SharedSecret`: each party's secret key with the other's public key yields the expected
  32-byte shared key, and both parties agree.

So the vectors are reproduced from their seeds. A failing `#guard` fails the build.
-/

namespace MikeVerification.Test
open MikeVerification.Impl Mike SHA3

/-- The seeds of the known-answer tests. -/
def seedA : ByteArray := ⟨Array.replicate 48 0⟩
def seedB : ByteArray := ⟨Array.replicate 48 1⟩

/-- One known-answer vector: secret and public keys of both parties and their shared key. -/
structure Vector' where
  skA : String
  pkA : String
  skB : String
  pkB : String
  secret : String

/-- All checks for one parameter set. -/
def check (pr : Prm) (v : Vector') : Bool :=
  match setup pr with
  | none => false
  | some S =>
    let party (sk pk : String) : Bool :=
      let x := decodeSk (ofHex sk)
      x % 8 == 3 && x < 2 ^ pr.e && toHex (encodeSk pr x) == sk &&
        toHex (keyGen pr S x).1 == pk && toHex (encodePk pr (decodePk pr (ofHex pk))) == pk
    let shared (sk pk : String) : Bool :=
      (sharedSecret pr (decodeSk (ofHex sk)) (ofHex pk)).map toHex == some v.secret
    toHex (encodeSk pr (skOfSeed pr seedA)) == v.skA &&
      toHex (encodeSk pr (skOfSeed pr seedB)) == v.skB &&
      party v.skA v.pkA && party v.skB v.pkB && shared v.skA v.pkB && shared v.skB v.pkA

-- SHA3-256 (FIPS 202 test vectors)
#guard toHex (sha3_256 ByteArray.empty) ==
  "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
#guard toHex (sha3_256 "abc".toUTF8) ==
  "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"
#guard toHex (sha3_256 ⟨Array.replicate 200 0xa3⟩) ==
  "79f38adec5c20307a98ef76e8324afbfd46cfd81b22e3973c65fa1bd9de31787"

-- AES-256 (FIPS 197, Appendix C.3)
#guard toHex ⟨DRBG.encrypt
    (DRBG.expandKey (ofHex "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"))
    (ofHex "00112233445566778899aabbccddeeff").data⟩ == "8ea2b7ca516745bfeafc49904b496089"

-- The secret-key sampling map of Algorithm 1, line 1.
#guard (List.range 64).all fun k => skOfBytes fastI (natToBytes (k * 977) 29) % 8 == 3

/-! ### FastMIKE -/

/-- Known-answer vector for `fastI`. -/
def vFastI : Vector' :=
  { skA := "93618fe99a8f9420497b246f735b27a019078a9d3ca6b2a001aec0b900"
    pkA := "4ede652ebcb53e5e68ae9feb567c182b202513a02cbed83494fa835a0b758965df7f4f2fb4231b2099a2bc2787171e05fa828f8d07190db56e3b694bfa1d90b5c8e98a1208be7739b15e8f6fb446bf26"
    skB := "437288916b4987cf94111f1585c656989e09241f57a3fe50476ff1c107"
    pkB := "b0fe4bd0ddef813387052ef05068eeecef5494927f8af029bce218d1fe33c3de1267a16099f3241ca1959017af134d7efeb1719d816e2c91b61ced0b9869a2f9e3ae10c16da2d669640fe82bec679826"
    secret := "f4b449a6930cfd65977fa7eee799df363277828cdb55218f8f914791d9913a98" }

#guard check fastI vFastI

/-- Known-answer vector for `fastIII`. -/
def vFastIII : Vector' :=
  { skA := "93618fe99a8f9420497b246f735b27a019078a9d3ca6b2a001aec0b9e07e680baf4443922a119178fb8101"
    pkA := "81958e9a6ff42ef47decfc6b3e9f8120055fd1aa7f8d96e4654ae74f7b3f3e5dfe16db412e50aa0c2c33f8d4ede057122633e9a67f544211bd3d541d0932dc74e790ec6a04e7606f18ea5ab8911b436597ad4aca82114f823270f643b0a46cb9a596c891e16b344af8f5fa720edaeedcb067ad53496a4559a108"
    skB := "437288916b4987cf94111f1585c656989e09241f57a3fe50476ff1c1670db30b14f5d2cd6769a22b55b702"
    pkB := "6f3ed103a83e08e90c7962fbb9ddabac88c3e588e9a65dbd6cb7ac4301acc3761411b89d9ffb19a7082edb112b5decfe69a898d0168e6494f10691fe05bdfe257741dcfd56a4b0eacf55e6ed2c440495b4410eb2a89525730c24b1cec183f7cd5841fc3f4e99ecf88adfea9622a121d9d1fe6ef3c96c307e1b07"
    secret := "0cbf9e39c26ce216280f120c59fd5d76d3d757980a997a558765687d022efec3" }

#guard check fastIII vFastIII

/-- Known-answer vector for `fastV`. -/
def vFastV : Vector' :=
  { skA := "93618fe99a8f9420497b246f735b27a019078a9d3ca6b2a001aec0b9e07e680baf4443922a119178fb8191d4c9d0a58f8c4f42410a638a320f"
    pkA := "9b93e154cd938f9d81069de16d2de5a687aba0a687b00f61f0f905eab0ff99effe1712cf3d11ee67e593a08c279b2541309606182890fff812b3c5d3c8ee3e527095d09dbe8274d05c8e726004448e0f1f599e9b91e6d1a2825b28dd9d7471fd2672e48e1da81a0081ed44cf15455471d9451d37dedba511a0201d353a48ba94181518ef9351ac99e4589c0ad69c1fa3ddc49468771e6220a35b729a79b47b12"
    skB := "437288916b4987cf94111f1585c656989e09241f57a3fe50476ff1c1670db30b14f5d2cd6769a22b55b71227595782ab0d6e7e6a3ae3fb1606"
    pkB := "9692f4dd6d575e058fac63f5af7a6275342bcb7996e09fd1670ddf8c63b79cbd47a32d7efa4602fe85e0812bc64f83816fae5fdc7ea849a51a1af234552fb972ecca98afb779301545f649ddfd909913e86a7eb33e9266a8195b781b170a115653f33a76b1d8026d740c63cb56c26814948cb0af82e31207fe4f27f07b02d5811f5fd13b31a42b625b314466daad090b7a2af29ee303e34f1d8990cb02e79011"
    secret := "e0d01b78840297be2211cf9cbe0960fb2d4aabaab34aa9530015da4a3320bd0b" }

#guard check fastV vFastV

/-! ### RigorousMIKE (`CONSERVATIVE_PARAMS_*` in `mike_py`) -/

/-- Known-answer vector for `rigorousI`. -/
def vRigorousI : Vector' :=
  { skA := "93618fe99a8f9420497b246f735b27a019078a9d3ca6b2a001aec0b9e07e680baf4443922a119178fb8191d4c9d005"
    pkA := "ed0a51f490ec6d9d48cd816bfda9451cb674082789f689f0b6a7ce72c3abcc66eed6a982218909de2b949ea82df2251529ad88bf84c6c3b2e4d776c6b91441c74f7f6d4397745bd3be971d2337c0b01cca43e9fc370cb1ad92990f2c3e91d11c"
    skB := "437288916b4987cf94111f1585c656989e09241f57a3fe50476ff1c1670db30b14f5d2cd6769a22b55b71227595702"
    pkB := "7f5bb6a3e1a7d46eadaec8bc8c0d746efcb6979a84518662c51f5e6e95dae3b5174b0b31c5df8bbddd12d26959c5b31120e9ee607841fe034d92fd6b96e4cbe383b3bd0a841ff6cba5da085321e644dc9123f1c14f7f7badec5c81961270931a"
    secret := "8946a2a7fc1fb34c29ca14147cedf54dbf74f41c3e25b613e01a3f56c51c9a43" }

#guard check rigorousI vRigorousI

/-- Known-answer vector for `rigorousIII`. -/
def vRigorousIII : Vector' :=
  { skA := "93618fe99a8f9420497b246f735b27a019078a9d3ca6b2a001aec0b9e07e680baf4443922a119178fb8191d4c9d0a58f8c4f42410a638a32df06fa6ea75aba6b48a499863fa606"
    pkA := "11dfac963f6c01013778b89fdec322e43ee110e98e0f75a66b465387a57fb1bc27b6399abf204fabc8a132afdf322ac3656d8fd0509ec005188ed57d5ab16f38aee283c33d07d512f99cc49ffd6e402e481e90bda21083636f4d94fd75d8eaa3997f79aabc0e7d9e16d7a3d962e3c430a14ef8e554442f7b81b0f819453646fa7228695728d64bbb395958ef90ba3113"
    skB := "437288916b4987cf94111f1585c656989e09241f57a3fe50476ff1c1670db30b14f5d2cd6769a22b55b71227595782ab0d6e7e6a3ae3fb16e60b84a5906b5496a58dee9e06ca09"
    pkB := "34beac6d45eeaacb6b7ad1cb9c891ef6055147626693d45dad798b703a0e2eaedc46b0016b2cb18cc7d0f8fb75a909f673d0ff369a967f067f62cfd2d2045e5d6444dd503c4dc809d0584283598820117f6426143a78c54698b1b4a2062eb75a443f463f9f7a2424dd5436d09327f3617459873d04a675d6e622ac990a6b2e3454223d0613aa6b4be7cc826cc4c87611"
    secret := "fc4238cd9ae0bcf27d8de5f3b34a2e4bfe6584d0ce176d5b6f8f10f50b7a01f8" }

#guard check rigorousIII vRigorousIII

/-- Known-answer vector for `rigorousV`. -/
def vRigorousV : Vector' :=
  { skA := "93618fe99a8f9420497b246f735b27a019078a9d3ca6b2a001aec0b9e07e680baf4443922a119178fb8191d4c9d0a58f8c4f42410a638a32df06fa6ea75aba6b48a499863fa616eae133074cc4857ac793655a4635c0f375cdbab7d365fe08"
    pkA := "31b8757577d28ea85b4474c4efd1a34f11be47003d15632ae5861b9a018c6f20755ee65e8c079108884af9be92176a5da4dd1defa737d25a2672c1a7a5cf91e4b665611bd65fe722c9fb19db1b6ccf75c2ac98f7e51732fa4e32097ca2501b06facaf1d489a13caee495014e5541500c7409ace1e6f1c69d593f0f65f8278f166e287b1b9997c421cfdd12fef1496b2d16781b0b5b4047b1bd420f7c8dc74d4e2f054f9913e8152485dd59f5f5872f58f64f1db4f852e4c70ec4423283672d0a"
    skB := "437288916b4987cf94111f1585c656989e09241f57a3fe50476ff1c1670db30b14f5d2cd6769a22b55b71227595782ab0d6e7e6a3ae3fb16e60b84a5906b5496a58dee9e06ca0914a1155eb6497097536b2ce73a4bb6218ad875c06dda9d00"
    pkB := "b959907cabb332fb6c1bd57e11857c7c66b7407ad037855f856aaea83074521fa1f7263b283101a1fa0ff63c2651694273fd35fb5cedf4de6ece659009e0afe88cbd8d71b0e8c1aa9f00cb7438dca45c2115dc65cfc637f4aefd2022dc63eb06448940eb74d262f1f8c9de7c2b67d95470633ca6da5f48739b3252b3b85c441504fb2b8b11ec03205f200fe9b3ec4982517a4d0a9df2c8d8a649cae20e6052a326ddb7dd1e5a0e4fac0f60bb090dcbfef81624be8a6c1f527c509e89c3c4cc08"
    secret := "29c9253cde836a86679c50c1ebf6925a763bc0c4143b1975da969e99aa3cc3c6" }

#guard check rigorousV vRigorousV

end MikeVerification.Test
