#include "runtime.h"

LV_FUN_DEF(lifted_11, y_4) {
  struct lamval* tmp_if_res_12;
  struct lamval* tmp_13;
  tmp_13 = lv_int(0);
  if (lv_as_bool(lv_EQUAL(y_4, tmp_13)))
  {
  struct lamval* tmp_14;
  tmp_14 = lv_int(0);
  tmp_if_res_12 = tmp_14;
  } else
  {
  struct lamval* tmp_15;
  tmp_15 = lv_int(-1);
  tmp_if_res_12 = lv_PLUS(lv_env_var(1), lv_APP(lv_env_var(0), lv_PLUS(y_4, tmp_15)));
  }
  return tmp_if_res_12;
}
LV_FUN_DEF(lifted_9, x_2) {
  struct lamval* env_10[] = {x_2, };
  return lv_fix(lifted_11, lv_env_size(env_10), env_10);
}
LV_FUN_DEF(lifted_18, n_7) {
  struct lamval* tmp_if_res_19;
  struct lamval* tmp_20;
  tmp_20 = lv_int(0);
  if (lv_as_bool(lv_EQUAL(n_7, tmp_20)))
  {
  struct lamval* tmp_21;
  tmp_21 = lv_int(1);
  tmp_if_res_19 = tmp_21;
  } else
  {
  struct lamval* tmp_22;
  tmp_22 = lv_int(-1);
  tmp_if_res_19 = lv_APP(lv_APP(lv_env_var(1), n_7), lv_APP(lv_env_var(0), lv_PLUS(n_7, tmp_22)));
  }
  return tmp_if_res_19;
}
int main() {
  struct lamval* env_8[] = {};
  struct lamval* tmp_16;
  tmp_16 = lv_clos(lifted_9, lv_env_size(env_8), env_8);
  struct lamval* env_17[] = {tmp_16, };
  struct lamval* tmp_23;
  tmp_23 = lv_fix(lifted_18, lv_env_size(env_17), env_17);
  struct lamval* tmp_24;
  tmp_24 = lv_int(8);
  lv_print(lv_APP(tmp_23, tmp_24)); printf("\n");
}

