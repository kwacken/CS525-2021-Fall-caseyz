ATS_SRCS = assign04.dats
ATS_OBJS = $(ATS_SRCS:.dats=_dats)
CPP_SRCS = prime.cpp
CPP_OBJS = $(CPP_SRCS:.cpp=_cpp)

CC ?= cc
PATSCC ?= patscc

all: $(ATS_OBJS) $(CPP_OBJS)

%_dats: %.dats
	$(PATSCC) $< -o $@ -DATS_MEMALLOC_LIBC -D_GNU_SOURCE

%_cpp: %.cpp
	$(CC) $< -o $@

clean:
	-rm -f $(ATS_OBJS)
	-rm -f $(CPP_OBJS)
	-rm -f $(ATS_OBJS:_dats=_dats.c)

.PHONY: clean
