export MAINROOT = $(shell pwd)

MAINFILE	= main
SUBDIRS		=
BUILDDIR	= build
LATEXMK_FLAGS	= -outdir=$(BUILDDIR) -pdf -f --interaction=nonstopmode

default: continuous


oneshot: deps
	latexmk $(LATEXMK_FLAGS) $(MAINFILE)

continuous: deps
	latexmk $(LATEXMK_FLAGS) -pvc $(MAINFILE)

deps: $(SUBDIRS) $(MISCDEP)
	@for x in $(SUBDIRS); do $(MAKE) -C $$x; done


.PHONY: clean distclean
clean:
	@for x in $(SUBDIRS); do $(MAKE) clean -C $$x; done
	latexmk $(LATEXMK_FLAGS) -C $(MAINFILE)
	rmdir $(BUILDDIR)

distclean:
	rm -rf $(BUILDDIR)

