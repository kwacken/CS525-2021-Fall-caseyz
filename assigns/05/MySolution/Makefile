SRCS = lambda0-infer.dats
OBJS = $(SRCS:.dats=_dats)
PATSCC ?= patscc

all: $(OBJS)

%_dats: %.dats
	$(PATSCC) $< -o $@ -DATS_MEMALLOC_LIBC -D_GNU_SOURCE

clean:
	-rm -f $(OBJS)
	-rm -f $(SRCS:.dats=.c)

.PHONY: clean
