SRCS = assign01.dats
OBJS = $(SRCS:.dats=_dats)
PATSCC ?= patscc

all: $(OBJS)

%_dats: %.dats
	$(PATSCC) $< -o $@ -DATS_MEMALLOC_LIBC

clean:
	-rm -f $(OBJS)
	-rm -f $(SRCS:.dats=.c)

.PHONY: clean
