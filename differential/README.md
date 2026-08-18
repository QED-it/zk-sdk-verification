# Differential harness

The harness uses a versioned JSON-lines protocol. `rust-oracle` executes a case against the
pinned zk-sdk and `ct-differential` is the Lean-side runner. The Lean runner deliberately
accepts only `boundary.*` operations today: those operations are the explicitly axiomatized
curve/transcript boundary, not extracted verifier bodies. As extracted targets become
executable, `model.*` handlers must call their generated Lean functions and must not delegate
the target function to Rust.

Run the committed corpus with:

```sh
python3 differential/build_oracle.py --source vendor/zk-elgamal-proof
cd verification && lake build ct-differential
cd .. && python3 differential/run.py --rust differential/bin/rust-oracle \
  --lean verification/.lake/build/bin/ct-differential
```

For patch equivalence, build a second oracle with `--scope zksdk --target
ZksdkRangeProof`; `differential/build_oracle.py` uses the same reviewed manifest and derived-worktree helper
as `extract.py`. Pass it as `--patched`. Every comparison is exact JSON after removing only
the diagnostic `engine` field.
