# How the receipts were made (2026-11-29, PST)

1. **formal-conjectures checkout.** The checkout used was made on 2026-11-20 by
   `git clone --depth 1`, when `main` was at `d8d031d4998c78575159ccab9a7a9e95ce043883`, then
   `lake exe cache get`. The module `FormalConjectures.WrittenOnTheWallII.GraphConjecture133` was
   built on 2026-11-21 (8,977 jobs). On 2026-11-29:
   - the fetch commands in the README (`git init`, `git fetch --depth 1 origin <sha>`,
     `git checkout FETCH_HEAD`) were run in a scratch directory. The tree was identical to the
     checkout used, apart from `.git` and `.lake`;
   - `lake exe cache get` ("No files to download") and
     `lake build FormalConjectures.WrittenOnTheWallII.GraphConjecture133` ("Build completed
     successfully (8977 jobs)") were re-run in the checkout used. `git status` stayed clean.
2. **`scripts/build.sh`**, 12:58:08 to 13:34:24, with `J=6` and `SWAPMAX_MB=9000` (the swap
   watchdog never fired), into a new, empty olean directory. Every step exited 0 with 0 errors.
   Per-step times and peak memory: `BUILD-TABLE.md`.
3. **`scripts/check_statements.sh`**, 13:34:44 to 13:35:13. Both steps exited 0.
4. **`scripts/check.py`** ran at the end of each script. Its output is in `summary.log`, and
   ends `RESULT: PASS` both times.
5. **Negative control** (not part of the repository): a scratch file that tries to prove
   `type_of% (conjecture133 G h)` from `radius_toNat_add_one_le_path`, and from
   `conjecture133_of_l_le_three` with only $\ell \le 7$, fails with two type-mismatch errors.

The sources compiled are the files listed in `SHA256SUMS`. Before staging, the 16 sources other
than `src/StatementCheck.lean` were checked byte for byte against the copies that produced the
earlier receipts of 2026-11-28 and 2026-11-29.
