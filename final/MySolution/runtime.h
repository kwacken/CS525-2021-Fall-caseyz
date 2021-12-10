#pragma once

#include <stdlib.h>
#include <stdio.h>

struct lamval {
  enum {
    LV_INT,
    LV_STR,
    LV_BOOL,
    LV_REF,
    LV_CLOS,
    LV_NIL,
    LV_CONS,
    LV_TUP,
  } tag;
  union {
    int int_val;
    const char* str_val;
    int bool_val;
    struct lamval* ref_val;
    struct {
      struct lamval* car_val;
      struct lamval* cdr_val;
    } cons;
    struct {
      struct lamval* fst_val;
      struct lamval* snd_val;
    } tup;
    struct {

    } clos_val;
  };
};

static inline void*
lv_malloc(size_t n) {
  void* p0;
  p0 = malloc(n);
  if (p0 != NULL) return p0;
  fprintf(stderr, "myalloc failed!!!\n");
  exit(1);
}

static inline struct lamval*
lv_int(int i) {
  struct lamval* p0;
  p0 = lv_malloc(sizeof(struct lamval));
  p0->tag = LV_INT; p0->int_val = i;
  return p0;
}

static inline struct lamval*
lv_bool(int i) {
  struct lamval* p0;
  p0 = lv_malloc(sizeof(struct lamval));
  p0->tag = LV_BOOL; p0->bool_val = i;
  return p0;
}

static inline struct lamval*
lv_nil() {
  struct lamval* p0;
  p0 = lv_malloc(sizeof(struct lamval));
  p0->tag = LV_NIL;
  return p0;
}

static inline struct lamval*
lv_str(const char* s) {
  struct lamval* p0;
  p0 = lv_malloc(sizeof(struct lamval));
  p0->tag = LV_STR; p0->str_val = s;
  return p0;
}

static inline struct lamval*
lv_tup(struct lamval* fst, struct lamval* snd) {
  struct lamval* p0;
  p0 = lv_malloc(sizeof(struct lamval));
  p0->tag = LV_TUP;
  p0->tup.fst_val = fst;
  p0->tup.snd_val = snd;
  return p0;
}

static inline struct lamval*
lv_cons(struct lamval* car, struct lamval* cdr) {
  struct lamval* p0;
  p0 = lv_malloc(sizeof(struct lamval));
  p0->tag = LV_CONS;
  p0->cons.car_val = car;
  p0->cons.cdr_val = cdr;
  return p0;
}

static inline struct lamval*
lv_ref(struct lamval* v) {
  struct lamval* p0;
  p0 = lv_malloc(sizeof(struct lamval));
  p0->tag = LV_REF; p0->ref_val = v;
  return p0;
}

static inline struct lamval*
lamval_HEAD(struct lamval* v) {
  return v->cons.car_val;
}

static inline struct lamval*
lamval_TAIL(struct lamval* v) {
  return v->cons.cdr_val;
}

static inline struct lamval*
lamval_FST(struct lamval* v) {
  return v->tup.fst_val;
}

static inline struct lamval*
lamval_SND(struct lamval* v) {
  return v->tup.snd_val;
}

static inline struct lamval*
lamval_ISNIL(struct lamval* v) {
  return lamval_bool(v->tag == LV_NIL);
}

static inline struct lamval*
lamval_REF_GET(struct lamval* v) {
  return v->ref_val;
}

static inline struct lamval*
lamval_REF_SET(struct lamval* v, struct lamval* o) {
  return v->ref_val = o;
}



static inline void
lv_print(struct lamval* x) {
  switch (x->tag) {
    case LV_CLOS:
      printf("<lamval_cfn>");
      break;
    case LV_INT:
      printf("%i", x->int_val);
      break;
    case LV_STR:
      printf("%s", x->str_val);
      break;
    case LV_BOOL:
      printf("%s", (x->bool_val) ? "true" : "false");
      break;
    case LV_REF:
      printf("&"); lv_print(x->ref_val);
      break;
    case LV_NIL:
      printf("nil");
      break;
    case LV_CONS:
      printf("("); lv_print(x->cons.car_val);
      printf(" . "); lv_print(x->cons.cdr_val);
      printf(")");
      break;
    case LV_TUP:
      printf("("); lv_print(x->tup.fst_val);
      printf(" , "); lv_print(x->tup.snd_val);
      printf(")");
      break;
  }
}



