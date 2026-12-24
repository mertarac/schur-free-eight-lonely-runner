.PHONY: quick verify lean paper clean

quick:            ## exact arithmetic and archived records (seconds)
	python3 verify_all.py

verify:           ## also recompile and rerun every search (under a minute on 10 cores)
	python3 verify_all.py --full

lean:             ## check the conditional Lean proof (downloads Mathlib the first time)
	cd lean && lake exe cache get && lake build

paper:            ## needs tectonic; pdflatex run twice also works
	cd paper && tectonic short_proof.tex

clean:
	rm -rf build
