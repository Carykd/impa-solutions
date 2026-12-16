# Lean 4 formal proof for IMPA Lv72/Lv73 infeasibility

Toolchain: Lean 4.37.0 (`leanprover/lean4:v4.37.0`).

## Files

- `Core.lean` — `LevelData` transcription of `solver.py:Level.apply`, finite
  merged-graph validity predicate `MergedValid` and executable `mergedOK`,
  soundness `mergedOK_sound`, and the one-step simulation theorem `apply_sim`.
- `Automata.lean` — parity-aware projected contract semantics, `NFA`,
  `RawPath`, raw synchronous/private product edges, visibility masks,
  compression relation certificate `RelTableValid`, node/tree validity
  `ValidNode`/`ValidTop`, root invariant `RootInvariant`, and semantic
  soundness proofs (`rawPath_of_trace_paths`, `rawPath_lift`,
  `validNode_accepts_run`, `rootInvariant_no_accept_path`,
  `validTop_blocks_run`).
- `Checker.lean` — executable token parser and Boolean checker
  (`checkNode`, `checkRel`, `checkRoot`, `checkTop`, `checkString`) with
  soundness `checkTop_sound` / `checkString_valid`.
- `Levels.lean` — literal `level72Data`/`level73Data` and
  `merged72Data`/`merged73Data` generated from solver.py's `Level(72)` /
  `Level(73)` data and `merged_graph`.
- `Main.lean` — bridge from the verifier (`VerifyRun`) to merged runs
  (`verify_to_merged`), abstract no-solution theorem
  `verified_seq_impossible`, concrete certificate checks `check72` /
  `check73`, and the final theorems:

  - `level72_no_verified_seq`
  - `level73_no_verified_seq`

## Build / check

From this directory:

```powershell
& "$env:USERPROFILE\.elan\bin\lake.exe" build Main
```

or compile the file directly:

```powershell
& "$env:USERPROFILE\.elan\bin\lake.exe" env lean Main.lean
```

Certificates consumed by `Main.lean` are at `../lean_cert/lv72.cert` and
`../lean_cert/lv73.cert`, produced by `../gen_lean_cert.py`.

No `sorry` is used.  Concrete `check72`/`check73` proofs use Lean's
`native_decide` to run the executable checker on the finite certificates;
the parameterized soundness theorems are ordinary Lean kernel proofs.
