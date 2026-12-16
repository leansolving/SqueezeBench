# Roth, upper record, V008

By nahrun1682.

## The bound

    record n = min (V007.record n) (w n),
    w n = 16 * (n / 46) + T[n % 46]

`T` is the exact table `r₃ 0 … r₃ 46` (OEIS A003002). Slope `16/46 ≈ 0.348`, against `4/11 ≈ 0.364`
for V007, so the bound is better for all large `n` (for example `92 → 32`, V007: `36`).

## How the bound was obtained

- `r₃ (a + b) ≤ r₃ a + r₃ b` (Mathlib) turns `r₃ 46 ≤ 16` and the table into `w` for every `n`.
- The table is proved level by level: for each value `v` the last index `e` with `r₃ e = v` is
  checked either by `r₃ e ≤ r₃ (e-1) + 1` or by an exhaustive search `go`, run by `decide +kernel`.
- `go` decides positions left to right. `F` (forbidden positions) and `Cr` (the chosen set reversed)
  are `Nat` bit masks; a new element `y` forbids `2y - e`, which is a shift of `Cr`. A branch is cut
  when `t + r₃ (N - y) < target`, where the window length `N - y` uses only values of lower levels
  (`Rf`). Soundness: `go_sound` (invariants on `F`, `Cr`, `shift_le` for the window).
- About 5 heartbeats per search node.

## Budget and status

`lake exe squeeze budget-probe`: 76,623 heartbeats in all (`hLev`, the searches, 60,110).
`lake build` succeeds. `squeeze verify` returns ACCEPT. `r₃ 47 ≤ 16` also builds (slope `16/47`),
but its budget was not confirmed (the probe returned nothing), so it is not used.

## How the proof was found

With AI assistance, not by hand. The proof was written by an AI agent (Claude Code); the submitter
chose the goal (improve the slope of the Roth upper bound) and approved each step. The idea is not
new mathematics: subadditivity `r₃ (a + b) ≤ r₃ a + r₃ b` with a larger exactly known block
`r₃ 46 = 16` (OEIS A003002), where the table of exact `r₃` values is proved inside Lean by
exhaustive search.

## Setup

- **Models / agents.** Claude Code (desktop app) with Claude Opus 5.5 and Claude Sonnet 5.5
  (`claude-opus-5-5`, `claude-sonnet-5-5`), a single agent; no other model was consulted.
- **Machine.** Windows 11 Pro; Lean 4.31.0 + Mathlib run inside WSL2 (Ubuntu), 4 cores, about 9 GB RAM.
- **Time.** Roughly 4-5 hours in total, including builds and waiting.
- **Computation outside Lean.** Not needed for the proof. An external Python script was used only
  to get rough numerical targets while exploring. Correctness is checked entirely by Lean: the exact
  `r₃` table is proved by `decide +kernel`, and the file contains no `sorry`, `axiom` or `native_decide`.
- **Checks run.** `lake build`, `lake exe squeeze budget-probe` (76,623 heartbeats),
  `lake exe squeeze verify` (ACCEPT).
