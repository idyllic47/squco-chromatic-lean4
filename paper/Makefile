PDFLATEX ?= pdflatex
FLAGS = -interaction=nonstopmode -halt-on-error

.PHONY: all clean
all: squco_chromatic.pdf

squco_chromatic.pdf: squco_chromatic.tex
	$(PDFLATEX) $(FLAGS) $<
	$(PDFLATEX) $(FLAGS) $<

clean:
	$(RM) squco_chromatic.aux squco_chromatic.log squco_chromatic.out squco_chromatic.toc squco_chromatic.fls squco_chromatic.fdb_latexmk squco_chromatic.synctex.gz
