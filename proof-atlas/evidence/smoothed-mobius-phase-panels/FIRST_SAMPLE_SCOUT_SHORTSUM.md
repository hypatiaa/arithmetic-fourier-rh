# Scout paired short sums for the first sample

`FirstSampleShortSumBatch.lean` generates the real and imaginary enclosures of the direct and reflected sums together. The generator shares each phase and checks the real fractional amplitude by two integer 50th-power comparisons. `build-first-sample-shortsum.py` writes adjacent blocks, merges them in a balanced tree, and verifies the four final components against the rational disk centers. Each completed export is committed by renaming a pending output file after Lean succeeds.

## Verified pilots

On Scout, Lean 4.35.0 verified the first 2,048 terms of each sum in a single noncompact pilot. The first 512 terms took 7.67 seconds and the 2,048-term pilot took 50.94 seconds. Their axiom reports contained `propext`, `Classical.choice`, and `Quot.sound`.

The modular runner verified two consecutive 512-term blocks and the merge on `[1,1025)`. It reused committed files on a repeated invocation. The public leaf interfaces were 7.3 KiB and 7.1 KiB, with 13 MiB private proof bodies per leaf. The merged public interface was 7.5 KiB and its private proof was 14 KiB. A separate modular audit imported the merged node and core without either leaf present in its import path. The merged theorem used the same three axioms. Its public interface SHA-256 is `bfeb8b7ac9ec15772ae5aa8c9e937ccfdfdeea2731dc8a966dde72ca9579ed12`.

The compiled per-component radii at precision `10^22` were measured from the exact `IsNear` fields.

| Terms on the half-open interval | Direct real | Direct imaginary | Reflected real | Reflected imaginary |
|---|---:|---:|---:|---:|
| `[1,513)` | `4.8825e-21` | `4.6631e-21` | `1.8946e-19` | `1.8941e-19` |
| `[513,1025)` | `4.3485e-21` | `4.3759e-21` | `2.5068e-19` | `2.5069e-19` |
| `[1,1025)` | `9.2310e-21` | `9.0391e-21` | `4.4014e-19` | `4.4010e-19` |

The builder’s rounding formulas give conservative estimates below `4.15e-16` per direct component and `4.15e-15` per reflected component at the full cutoff. These estimates concern interval radius. The final kernel check also tests the displacement of each interval center from its prescribed rational center.

`FirstSampleShortSumAssembly.lean` transfers the two compact disks to the existing `firstDirectSumDisk` and `firstReflectedSumDisk` hypotheses. Scout verified the transfer theorem with the same three axioms.

## Full Scout replay

The isolated output directory is `/home/saphir/first_sample_shortsum_20261205.E7oufQnd/modular2`. The full replay began with three workers under PID `3138946`. The authorized restart increased concurrency to six under PID `3140733`. There were 147 committed artifacts at the initial count and 150 when the old workers had exited. Replay status and errors are recorded in `full-run.log` and the current PID is stored in `full-run.pid` in the output directory.

For an unattended foreground invocation after the previous runner and its children have exited, use the same output and precision settings so the runner reuses the existing leaf exports.

```sh
cd /home/saphir/first_sample_shortsum_20261205.E7oufQnd
python3 -u build-first-sample-shortsum.py \
  --lean "$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean" \
  --imports /home/saphir/first_sample_contour_20261205.6XEjl6VR/olean \
  --mathlib-root "$HOME/rule30_theorem_library/v36" \
  --out modular2 --jobs 6
```

## Final replay

The initial driver built the full paired rectangle `ShortSum000001To691009.olean`. Its original terminal checker used a raw cast expression that the pinned rational recognizer rejects. The corrected `FirstSampleShortSumFinalize.lean` passed a separate kernel test of the identical final checker on a conditional exact-center rectangle. The current source `build-first-sample-shortsum.py` was staged as `build-first-sample-shortsum.next.py` on Scout to keep the active driver’s file separate. After the full-width merged artifact exists, that corrected driver can replay the final audit without rebuilding any numerical shard or merge.

```sh
cd /home/saphir/first_sample_shortsum_20261205.E7oufQnd
python3 -u build-first-sample-shortsum.next.py \
  --lean "$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean" \
  --imports /home/saphir/first_sample_contour_20261205.6XEjl6VR/olean \
  --mathlib-root "$HOME/rule30_theorem_library/v36" \
  --out modular2 --finalize-only
```

At 21:36:19 UTC on 2026-12-05 the corrected audit committed. It recorded 1,350 of 1,350 leaves, 691,008 of 691,008 paired terms, and 1,349 of 1,349 joins. `firstSamplePairedShortSumDisks` uses only `propext`, `Classical.choice`, and `Quot.sound`. The final merged public interface SHA-256 is `3511eab034eb799d274c18b9529a8db67f732e5fb089c40029ee9cffbc61ec8f`. The paired audit public interface SHA-256 is `188ba0415228ce8e7202ff339a6a96acf1330fc920dba004de88608cc3967666`.

The modular closure of both grid disks and the conditional compact composition passed in the separate Scout staging directory. The pilot audit imported the 1,024-term compact merge and both grid disks. It took 2.10 seconds, peaked at 2,278,448 KiB RSS, and reported only `propext`, `Classical.choice`, and `Quot.sound` for both the compact composition and the compact pilot. The staged `FirstSampleCompactCompose.olean` has SHA-256 `1f2540d8adca96c3702a63f54919315f3019b9bbbe0b4bdba28bc28523c8aead`.

The `compact-replay` directory preserves the staged Lean entry points and the conditional finalizer test. To recreate the staged closure, use `build-first-sample-compact-bridge.py` with `--sources` for this research directory and its `compact-replay` subdirectory, `--imports` for the paired output and original pinned import directories, and a separate `--out` directory. Pass `--allow FirstSampleShortSumBatch` to reuse the built compact core and select `FirstSampleCompactCompose` as the module to compile. The staging runner rewrites its copies into module mode and preserves the original Lean sources.

The exact final theorem `firstSampleBox_certified : FVLT.PhaseAwarePanels.FirstPanel.firstSampleBox` then compiled with the same three axioms. Its source SHA-256 is `b67190de938e5adb90f14837a72e860fbfd988bc91f0a46e3b9c0f842e8f3e3e`. Its public and private `.olean` parts have SHA-256 `8bdc64bb8a0f04f4a0683d4446b1c6dc927b30531263445aa1e6a7af2531d809` and `8c2fd781924a862ca9573ec9f790c4a8bf1834e0d9cef6e791ba43cfb0e9cd07`, respectively. Reproduce the final compilation from the staged sources with the following command.

```sh
cd /home/saphir/first_sample_compact_bridge_20261205.ywENSUuV
paired=/home/saphir/first_sample_shortsum_20261205.E7oufQnd/modular2
original=/home/saphir/first_sample_contour_20261205.6XEjl6VR/olean
libraries=$(find "$HOME/rule30_theorem_library/v36/.lake/packages" -type d \
  -path '*/.lake/build/lib/lean' -printf '%p:' | sed 's/:$//')
LEAN_PATH="$PWD:$paired:$original:$libraries" \
  "$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean" -j1 \
  -o FirstSampleCompactFinal.olean FirstSampleCompactFinal.lean
```

## Independent target-module replay

`compact-replay/ReplayCompactTarget.lean` takes the private declarations from one named target and replays them using `Kernel.Environment.replay` with the target’s usual exported imports. Each target below contained one declaration and passed. The paired leaves and joins had already been checked individually when their modules were built.

| Target | Elapsed | Peak RSS |
|---|---:|---:|
| `ShortSum000001To691009` | 2.12 s | 2,504,804 KiB |
| `AuditShortSum000001To691009` | 1.90 s | 2,505,228 KiB |
| `FirstSampleCompactFinal` | 2.11 s | 2,801,360 KiB |

With the same stage and import paths as above, put the pinned Lean toolchain directory on `PATH` and replay the named targets. The exported-import loader avoids reading the private leaf proof bodies into the final proof environment.

```sh
bin="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"
export PATH="$bin:$PATH"
export LEAN_PATH="$PWD:$paired:$original:$libraries"
for target in ShortSum000001To691009 AuditShortSum000001To691009 FirstSampleCompactFinal; do
  "$bin/lean" -j1 --run ReplayCompactTarget.lean "$target"
done
```

The local copies of the compile, replay, and progress receipts are in `compact-replay`. The proof body artifacts remain in the isolated Scout directories. This proof closes the one fixed phase sample stated by `firstSampleBox`.
