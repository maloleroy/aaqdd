BUILD_DIR ?= $(abspath ../build-research)
TEX_DIR ?= $(abspath ../build-paper)

.PHONY: all pdf verify experiments figures clean
all: pdf

pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir="$(TEX_DIR)" main.tex
	cp "$(TEX_DIR)/main.pdf" main.pdf

verify:
	cd .. && lake build Aaqdd Aaqdd.Reference aaqdd-cert && test/replay.sh && test/replay.sh --reference && uv run python test/certified_cli.py
	cmake -S .. -B "$(BUILD_DIR)" -GNinja -DCMAKE_BUILD_TYPE=Release -DCMAKE_CXX_COMPILER=clang++
	cmake --build "$(BUILD_DIR)"
	ctest --test-dir "$(BUILD_DIR)" --output-on-failure -j2
	cd ../analysis && uv run ruff check .

experiments:
	cd .. && lake build aaqdd-cert
	mkdir -p "$(BUILD_DIR)"
	cd ../analysis && uv run python certified_bench.py --output "$(BUILD_DIR)/certified.json"

figures:
	cd ../analysis && uv run python plot_results.py

clean:
	latexmk -C -outdir="$(TEX_DIR)" main.tex
