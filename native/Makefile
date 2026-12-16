# Reference programs built from the vendored CORE-MATH sources.
CC ?= cc
CFLAGS ?= -O2

all: ref64-expm1 hash32-expm1

ref64-expm1: ref64.c core-math/binary64/expm1/expm1.c
	$(CC) $(CFLAGS) -o $@ $^ -lm

hash32-expm1: hash32.c core-math/binary32/expm1/expm1f.c
	$(CC) $(CFLAGS) -o $@ $^ -lm

clean:
	rm -f ref64-expm1 hash32-expm1

.PHONY: all clean
