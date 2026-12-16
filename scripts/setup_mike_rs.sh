#!/bin/sh
# Fetch mike_rs at the commit used for differential testing and build the Rust driver
# (scripts/mike_diff_rs) for both parameter families.
#
# mike_rs does not export its public-key type, so we append one re-export line to
# src/mike/mod.rs. It changes no behaviour.
set -eu
cd "$(dirname "$0")/mike_diff_rs"
COMMIT=29052e0
if [ ! -d mike_rs ]; then
  git clone https://github.com/tensor-MIKE/mike_rs mike_rs
  git -C mike_rs checkout "$COMMIT"
  echo 'pub use mike_impl::{MikeError, MikePublicKey};' >> mike_rs/src/mike/mod.rs
fi
cargo build --release
cargo build --release --features conservative_parameters --target-dir target-rig
echo "Fast driver:     $(pwd)/target/release/mike_diff_rs"
echo "Rigorous driver: $(pwd)/target-rig/release/mike_diff_rs"
