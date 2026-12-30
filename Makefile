PYTHON ?= python3
MDTEXPDF ?= mdtexpdf
PAPER_PDF := solid-spherical-wedges-3d-polya-all-frequency.pdf
PUBLIC_INPUTS := README.md Makefile PROVENANCE.md paper.md $(PAPER_PDF) \
	intro/intro.md intro/intro.pdf intro/figures/fig1_wedge_geometry_and_ratios.pdf \
	figures/make_figures.py figures/fig1_angular_bounds_and_quarter_step.pdf figures/fig2_all_frequency_wedge_ratios.pdf \
	code/requirements.txt code/verify_wedges.py \
	lean/AxiomsCheck.lean lean/SphericalWedges.lean lean/lakefile.toml lean/lean-toolchain lean/lake-manifest.json \
	lean/SphericalWedges/AngularCounting.lean lean/SphericalWedges/Assembly.lean lean/SphericalWedges/Basic.lean \
	lean/SphericalWedges/QuarterStep.lean \
	results/verify_wedges.txt results/mpmath_crosscheck.txt results/verify_sabotage.txt results/lean_check.txt results/boundary_scan.txt

.PHONY: all check mpmath scan sabotage figures pdf lean sums verify-sums clean

all: check mpmath scan sabotage figures pdf

check:
	@mkdir -p results
	$(PYTHON) -I code/verify_wedges.py --exact > results/verify_wedges.txt || { rm -f results/verify_wedges.txt; exit 1; }
	@tail -n 3 results/verify_wedges.txt

mpmath:
	@mkdir -p results
	$(PYTHON) -I code/verify_wedges.py --mpmath > results/mpmath_crosscheck.txt || { rm -f results/mpmath_crosscheck.txt; exit 1; }
	@tail -n 3 results/mpmath_crosscheck.txt

scan:
	@mkdir -p results
	$(PYTHON) -I code/verify_wedges.py --scan > results/boundary_scan.txt || { rm -f results/boundary_scan.txt; exit 1; }
	@tail -n 3 results/boundary_scan.txt

sabotage:
	@mkdir -p results
	$(PYTHON) -I code/verify_wedges.py --sabotage > results/verify_sabotage.txt || { rm -f results/verify_sabotage.txt; exit 1; }
	@tail -n 3 results/verify_sabotage.txt

figures:
	$(PYTHON) -I figures/make_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.pdf)
	$(MDTEXPDF) convert --read-metadata $< $@

intro/intro.pdf: intro/intro.md $(wildcard intro/figures/*.pdf)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf

lean:
	cd lean && lake build && lake env lean AxiomsCheck.lean && lake env leanchecker SphericalWedges

sums:
	printf '%s\n' $(PUBLIC_INPUTS) | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf
