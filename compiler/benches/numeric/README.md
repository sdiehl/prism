# FloatBuf ownership experiment

From the repository root, supply an LLVM-capable split image and a new output directory. Use the matching runtime sources and Clang.

```sh
python3 compiler/benches/numeric/run.py compiler/target/standalone target/numeric --samples 17
```

The driver builds nine ordinary Prism programs at O2 and saves their LLVM. It checks expected output and leak counters separately from timing. Each timing round runs the binaries in a seeded shuffle. The first round warms the binaries. Times in results.json are child user plus system CPU in ms, including process startup. Cell bytes are cumulative allocation, not RSS. The copy probe counts pointer changes across the actual runtime setter.

## Unboxed arithmetic

The compiler keeps binary64 values in raw words through straight-line loop arithmetic. It boxes a carried sum at the exit. Unknown consumers and unsupported control flow retain the ordinary calling convention. Arrays, byte buffers and SIMD pair stores consume owned arguments while preserving shared inputs.

These measurements compare the previous loop lifting and consuming stores with unboxed arithmetic. Both builds ran in the same seeded shuffle for 31 rounds on the M5. Other builds were active. Use the cell counts for regression checks.

| Program       | Elements | Cells before | Cells after | CPU before (ms) | CPU after (ms) |
| ------------- | -------: | -----------: | ----------: | --------------: | -------------: |
| dot           |  262,144 |    1,048,622 |          47 |           23.55 |           4.38 |
| saxpy         |  262,144 |    1,310,765 |          45 |           34.35 |          10.18 |
| update_kernel |  262,144 |      786,483 |          51 |           23.56 |           9.12 |
| shared        |    4,096 |       12,334 |          46 |            2.28 |           2.02 |

Run `python3 compiler/benches/buffer_growth.py IMAGE/bin/prism --full --require-linear` to check the default and forced-general routes, retained aliases, copy counts and allocation limits.

## Loop lifting and consuming stores

The optimized worker carries state across the back edge and runs output in the caller after the final iteration. A shared destination still needs a copy on its first write. The setter consumes its arguments and preserves the runtime sharing check. Neither annotations nor static disjointness assumptions are needed.

| Program       | Elements | Copies | Allocated bytes | CPU ms |
| ------------- | -------: | -----: | --------------: | -----: |
| update        |    4,096 |      0 |         427,424 |   1.42 |
| shared        |    4,096 |      1 |         460,288 |   1.42 |
| shared_kernel |    4,096 |      1 |         460,568 |   1.43 |
| dot           |  262,144 |      — |      37,750,240 |  16.00 |
| saxpy         |  262,144 |      0 |      46,138,808 |  23.40 |

Medians of 17 rounds on the same M5 as the baseline below. Measurements were taken separately under varying machine load. Use the copy, allocation and RC counters for regression checks. The consuming setter saved 262,144 increments and 262,144 decrements on SAXPY. The benchmark runs the setter variants below only with older images that use the borrowed entry point.

## Baseline on Apple M5, macOS arm64, Clang 22.1.8

Local development image reporting 0.44.0. Medians of 17 rounds. Small timing differences fall within run-to-run variation. Both the default and forced-general builds also agreed at size 64 on every fixture.

| Program       |  Elements | Copies | Allocated bytes | CPU ms |
| ------------- | --------: | -----: | --------------: | -----: |
| update        |     4,096 |  4,096 |     167,776,800 |  16.78 |
| update_kernel |     4,096 |      0 |         427,664 |   1.86 |
| shared        |     4,096 |  4,096 |     167,777,232 |  16.72 |
| shared_kernel |     4,096 |  4,096 |     167,777,232 |  16.78 |
| transfer      |     4,096 |      1 |         460,248 |   1.83 |
| dot           |   262,144 |      — |   1,973,424,552 | 652.67 |
| dot_kernel    |   262,144 |      — |      37,750,480 |  18.63 |
| saxpy         |   262,144 |      0 |      46,138,808 |  28.22 |
| matrix        | 512 × 512 |      — |       6,297,784 |  19.46 |

The hot update in main copied 128 MiB of payload. Moving the loop and its scalar result to a helper let the existing compiler lift a state loop. With a retained alias, returning both sums from one helper still missed that optimization. Passing the buffer to a helper and reading the old value in the caller kept the old contents intact with one copy. The dot product also gained a loop worker despite having no writable array. Inspect the lowered files and compare the exit continuations in compiler/src/Lower/Loop.pr. A source-level refactoring changes multiple costs at once. These ratios do not predict the speedup of a compiler patch.

## Separating the effects

Only the two fixed, zero-copy workloads below use unchecked setters. The script requires a single store site and checks the exact input with an instrumented executable first. This observation does not prove static uniqueness. Never use these benchmark variants to compile arbitrary code. All variants retain bounds checks.

| Setter at 262,144 elements              | SAXPY ms | Update ms |
| --------------------------------------- | -------: | --------: |
| Relinked ordinary runtime               |    27.50 |     19.38 |
| Skip sharing check, retain RC pair      |    28.30 |     19.47 |
| Consume reference, retain sharing check |    27.78 |     18.53 |
| Consume reference, skip sharing check   |    27.03 |     19.18 |

Consuming saves exactly 262,144 increments and 262,144 decrements per zero-copy fixture. Allocation stays unchanged. The checked consuming variant also passes the live-alias transfer fixture.

In the separate unboxed C control, SAXPY took 25.21 ms with ordinary pointers and 25.12 ms with a restricted destination. Clang emitted a runtime overlap test only in the former. Both vectorized at width two. The independent dot product has two read-only inputs. The update has one pointer. Neither needs a disjointness promise. The controls compare all output bits with a scalar build and disable FP contraction.

The actual matrix kernel already restricts its fresh output. Removing that qualifier in a private copy gave 19.62 ms versus 19.59 ms with it. Both inner loops vectorized. See the .remarks and .ll files. No evidence here justifies new surface annotations for these kernels.
