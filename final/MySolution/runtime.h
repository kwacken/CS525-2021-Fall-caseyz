#pragma once

#include <stdlib.h>
#include <stdio.h>

typedef struct lamval* (*lamval_fun_t)(struct lamval*, struct lamval**);

#define LV_FUN_DEF(NAME, ARG)			\
  struct lamval* NAME (struct lamval* ARG, struct lamval** env)

#define lv_env_size(A) ((sizeof(A)) / (sizeof(A[0])))

#define lv_env_var(VAR) (env[VAR])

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
      lamval_fun_t fun;
      size_t env_len;
      struct lamval** env;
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
lv_clos(lamval_fun_t fun,
	size_t env_len,
	struct lamval* env[]) {
  struct lamval* p0;
  p0 = lv_malloc(sizeof(struct lamval));
  p0->tag = LV_CLOS;
  p0->clos_val.fun = fun;
  p0->clos_val.env_len = env_len;
  p0->clos_val.env = lv_malloc(sizeof(struct lamval*) * env_len);
  for (size_t i = 0; i < env_len; ++i) {
    p0->clos_val.env[i] = env[i];
  }
  return p0;
}

static inline struct lamval*
lv_fix(lamval_fun_t fun,
	size_t env_len,
	struct lamval* env[]) {
  struct lamval* p0;
  p0 = lv_malloc(sizeof(struct lamval));
  p0->tag = LV_CLOS;
  p0->clos_val.fun = fun;
  p0->clos_val.env_len = env_len;
  p0->clos_val.env = lv_malloc(sizeof(struct lamval*) * env_len + 1);
  p0->clos_val.env[0] = p0;
  for (size_t i = 1; i < env_len + 1; ++i) {
    p0->clos_val.env[i] = env[i - 1];
  }
  return p0;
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
lv_HEAD(struct lamval* v) {
  return v->cons.car_val;
}

static inline struct lamval*
lv_TAIL(struct lamval* v) {
  return v->cons.cdr_val;
}

static inline struct lamval*
lv_FST(struct lamval* v) {
  return v->tup.fst_val;
}

static inline struct lamval*
lv_SND(struct lamval* v) {
  return v->tup.snd_val;
}

static inline struct lamval*
lv_ISNIL(struct lamval* v) {
  return lv_bool(v->tag == LV_NIL);
}

static inline struct lamval*
lv_REF_GET(struct lamval* v) {
  return v->ref_val;
}

static inline struct lamval*
lv_REF_SET(struct lamval* v, struct lamval* o) {
  return v->ref_val = o;
}

static inline struct lamval*
lv_PLUS(struct lamval* v, struct lamval* o) {
  return lv_int(v->int_val + o->int_val);
}

static inline struct lamval*
lv_EQUAL(struct lamval* v, struct lamval* o) {
  return lv_bool(v->int_val == o->int_val);
}

static inline struct lamval*
lv_APP(struct lamval* f, struct lamval* a) {
  return f->clos_val.fun(a, f->clos_val.env);
}

static inline int
lv_as_bool(struct lamval* b) {
  return b->bool_val;
}

static inline void
lv_print(struct lamval* x) {
  switch (x->tag) {
    case LV_CLOS:
      printf("<lv_cfn>");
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



