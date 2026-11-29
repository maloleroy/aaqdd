# Research artifact

[Product-chain study](main.pdf) · [LaTeX source](main.tex) · [Measured results](../analysis/results/README.md) · [Scope and errata](KNOWN_ISSUES.md)

This historical study covers the product-chain specialization, the truncation and measurement proofs, structural cost bounds, and measurements. The default Lean library now verifies the graph algorithms of the native C++ simulator. [Theory notes](../doc/main.pdf) · [Proof map](../doc/FORMALIZATION.md) The report builds with pdfLaTeX, latexmk, Latin Modern, TikZ, booktabs and standard mathematics packages.

```sh
make -C paper pdf
```

After following the root build instructions, run the proof audit, executable cross-checks, CTest suite and Python lint together. Set `BUILD_DIR` to the absolute path of an existing CMake build to reuse it.

```sh
make -C paper verify
make -C paper experiments
```

The experiments target writes a fresh certified dataset under the local build directory. For the paired native timing study, build `prompt` in Release mode at revisions `04ed341` and `e11569f` with the same compiler. The [results guide](../analysis/results/README.md) gives the comparison command and recorded timings.

## Archived ACM manuscript

The [prototype PDF](prototype.pdf) and [source](prototype.tex) preserve the earlier Aer and MQT DDSIM comparison. Read the [errata](KNOWN_ISSUES.md) alongside its numerical soundness and per-gate budget claims. The archived results and figures remain under `analysis/results/`. To recreate that experiment use commit `2bec25369fb9ff0793f6b62b1ceb7e25034e1cbe` and the build and experiment commands at that revision.
