PDF = js-semantics.pdf
TEX = paper.tex
BIB = refs.bib

.PHONY: all pdf clean arxiv

all: pdf

pdf: $(PDF)

$(PDF): $(TEX) $(BIB)
	latexmk -pdf -interaction=nonstopmode -halt-on-error $(TEX)
	cp paper.pdf $(PDF)

arxiv: $(PDF)
	rm -f js-semantics-arxiv.tar.gz
	tar -czf js-semantics-arxiv.tar.gz paper.tex paper.bbl

clean:
	latexmk -C
	rm -f $(PDF) js-semantics-arxiv.tar.gz
