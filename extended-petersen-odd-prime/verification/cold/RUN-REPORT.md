# Complete clean source-only replay

The public replay script was executed through all 31 modules, in one fresh temporary build directory, using the pinned Lean 4.33.1 toolchain and previously prepared external Mathlib/dependency libraries. No prior project .olean files were imported. All 31 sources compiled with strict settings; the overall command exited 0. Each of the 170 printed checks was axiom-free or depended only on a subset of propext, Classical.choice and Quot.sound.

Each per-module cold log is byte-identical to its staged author and independent logs. The cold module order matches MODULES.txt exactly. The cold-receipts.tsv table records exact source, log and newly generated object hashes. The supplied objects are not included in this repository.

30 of 31 newly generated object hashes match the historical independent artifacts; OddEPGArithmetic.olean differs from its earlier independent artifact but matches the original author artifact. The exact input source bytes and all endpoint logs match in both runs. No explanation based solely on a binary hash is asserted; compiler invocation settings and source paths can influence build artifacts. The differing historical hash and the new hash are preserved in the table rather than concealed.

The original one-shot console transcript had SHA-256 4f52e338e4b8da719571dbf981c0ce80c8a4a21020934bebb525df832c83eb5b. In replay-transcript.txt, only the private temporary build-directory prefix has been replaced with <fresh-build-directory>; relative module names, output hashes, source/hash checks and axiom logs are unmodified. The per-module cold logs are exact log bytes without any rewriting.

This is a fresh whole-project source rebuild against pinned prebuilt external dependencies, not a claim that external cache retrieval or a from-source compiler build was tested. It is formal machine verification, not peer review.
