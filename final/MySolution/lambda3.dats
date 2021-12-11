(* ****** ****** *)
//
#include
"share/atspre_staload.hats"
//
#staload "./../../mylib/mylib.dats"
//
(* ****** ****** *)
//
#staload "./lambda2.dats"
#staload "./lambda1.dats"
//
(* ****** ****** *)

typedef t3var = t2var

datatype t3val =
  | T3Vvar of t3var
  | T3Vtmp of t3var
  | T3Venv of int
  | T3Vclos of (t3var, t3var)
  | T3Vfix of (t3var, t3var)
  | T3Vemp of ()
  | T3Vint of int
  | T3Vbtf of bool
  | T3Vstr of string
  | T3Vopr of (t1opr, mylist(t3val))
  | T3Vapp of (t3val, t3val)
  | T3Vtup of (t3val, t3val)
  | T3Vfst of t3val | T3Vsnd of t3val
  | T3Vnil of ()
  | T3Vcons of (t3val, t3val)
  | T3Visnil of t3val
  | T3Vhead of t3val | T3Vtail of t3val
  | T3Vref_new of t3val
  | T3Vref_get of t3val | T3Vref_set of (t3val, t3val)
and t3env =
| T3Enil of ()
| T3Econs of (t2var, t3val, t3env)

datatype t3ins =
  | T3Idecl of (t3var)
  | T3Iassign of (t3var, t3val)
  | T3Icapture of (t3var, t3env)
  | T3Iift of (t3val, mylist(t3ins), mylist(t3ins))
  | T3Iret of (t3val)

datatype t3fun =
  | T3Fdecl of (t3var, t3var, mylist(t3ins))

typedef t3ins_list = mylist(t3ins)
typedef t3fun_list = mylist(t3fun)

(* ****** ****** *)

extern fun
print_t3ins : (t3ins) -> void
extern fun
fprint_t3ins : (FILEref, t3ins) -> void

overload print with print_t3ins
overload fprint with fprint_t3ins

extern fun
print_t3val : (t3val) -> void
extern fun
fprint_t3val : (FILEref, t3val) -> void

overload print with print_t3val
overload fprint with fprint_t3val

(* ****** ****** *)

fun t3env_lookup(env: t3env, v: t2var): t3val =
  case- env of
  | T3Econs(x, r, rest) =>
    if t2var_equal(v, x)
    then r
    else t3env_lookup(rest, v)

fun t3env_as_capture(env: t3env): t3env = loop(env, 0)
where {
  fun loop(env: t3env, i: int) =
    case+ env of
    | T3Enil () => T3Enil
    | T3Econs(x, _, rest) => T3Econs(x, T3Venv(i), loop(rest, i + 1))
}

fun mk_tmp_assign(v: t3val, ins: t3ins_list, funs: t3fun_list):
  (t3val, t3ins_list, t3fun_list) =
  let
    val tmp_id = t2var_new_t1var("tmp")
  in
    (T3Vtmp(tmp_id), T3Iassign(tmp_id, v) :: T3Idecl(tmp_id) :: ins, funs)
  end

(* ****** ****** *)

fun trans23(t : t2erm): (t3val, t3ins_list, t3fun_list)
= let val (v, ins, funs) = help(t, T3Enil(), mylist_nil(), mylist_nil())
  in (v, mylist_reverse(ins), mylist_reverse(funs)) end
where {
  fun help(t: t2erm,
           env: t3env,
           ins: t3ins_list,
           funs: t3fun_list):
           (t3val, t3ins_list, t3fun_list) = (
  case- t of
  | T2Mlam(x1, T1, t2) => let
      val env_id = t2var_new_t1var("env")
      val fun_id = t2var_new_t1var("lifted")
      val (v, f_ins, funs0) =
        help(t2, T3Econs(x1, T3Vvar(x1), t3env_as_capture(env)), nil, funs)
    in
      (T3Vclos(fun_id, env_id),
        T3Icapture(env_id, env) :: ins,
        T3Fdecl(fun_id, x1, mylist_reverse(T3Iret(v) :: f_ins)) :: funs0)
    end
  //
  | T2Mfix(f1, x2, T1, T2, t3) => let
      val env_id = t2var_new_t1var("env")
      val fun_id = t2var_new_t1var("lifted")
      val ext_env = T3Econs(f1, T3Vvar(f1), env)
      val (v, f_ins, funs0) =
        help(t3,
             T3Econs(x2, T3Vvar(x2), t3env_as_capture(ext_env)),
             nil, funs)
    in
      (T3Vfix(fun_id, env_id),
        T3Icapture(env_id, env) :: ins,
        T3Fdecl(fun_id, x2, mylist_reverse(T3Iret(v) :: f_ins)) :: funs0)
    end
  //
  | T2Mapp(t1, t2) => let
      val (v1, ins0, funs0) = help(t1, env, ins, funs)
      val (v2, ins1, funs1) = help(t2, env, ins0, funs0)
    in
      (T3Vapp(v1, v2), ins1, funs1)
    end
  //
  | T2Mvar(x) => (t3env_lookup(env, x), ins, funs)
  //
  | T2Mlet(x, t1, t2) => let
      val (v1, ins0, funs0) = help(t1, env, ins, funs)
      val (v2, ins1, funs1) = mk_tmp_assign(v1, ins0, funs0)
    in
      help(t2, T3Econs(x, v2, env), ins1, funs1)
    end
  //
  | T2Mopr(opr, ts) => (let
      val (vs, ins0, funs0) = loop(ts, nil(), ins, funs)
    in (T3Vopr(opr, mylist_reverse(vs)), ins0, funs0) end) where {
    fun loop(l: mylist(t2erm),
             acc: mylist(t3val),
             ins: t3ins_list,
             funs: t3fun_list): (mylist(t3val), t3ins_list, t3fun_list) =
      case+ l of
      | nil() => (acc, ins, funs)
      | x :: rest => let
        val (v, ins0, funs0) = help(x, env, ins, funs)
      in loop(rest, v :: acc, ins0, funs0) end
  }
  //
  | T2Memp()  => mk_tmp_assign(T3Vemp(), ins, funs)
  | T2Mint(x) => mk_tmp_assign(T3Vint(x), ins, funs)
  | T2Mbtf(x) => mk_tmp_assign(T3Vbtf(x), ins, funs)
  | T2Mnil()  => mk_tmp_assign(T3Vnil(), ins, funs)
  | T2Mstr(x) => mk_tmp_assign(T3Vstr(x), ins, funs)
  //
  | T2Mift(t1, t2, t3) => let
      val res_id = t2var_new_t1var("tmp_if_res")
      val (cond_tmp, ins0, funs0) = help(t1, env, T3Idecl(res_id) :: ins, funs)
      val (b1_tmp, ins1, funs1) = help(t2, env, mylist_nil(), funs0)
      val (b2_tmp, ins2, funs2) = help(t3, env, mylist_nil(), funs1)
      val assgn_b1 = T3Iassign(res_id, b1_tmp)
      val assgn_b2 = T3Iassign(res_id, b2_tmp)
    in
      (T3Vtmp(res_id),
        T3Iift(cond_tmp,
               mylist_reverse(assgn_b1 :: ins1),
               mylist_reverse(assgn_b2 :: ins2))
        :: ins0,
        funs2)
    end
  //
  | T2Mtup(t1, t2) => let
      val (v1, ins0, funs0) = help(t1, env, ins, funs)
      val (v2, ins1, funs1) = help(t2, env, ins0, funs0)
    in
      (T3Vtup(v1, v2), ins1, funs1)
    end
  | T2Mfst(t1) => let
      val (v1, ins0, funs0) = help(t1, env, ins, funs)
    in
      (T3Vfst(v1), ins0, funs0)
    end
  | T2Msnd(t1) => let
      val (v1, ins0, funs0) = help(t1, env, ins, funs)
    in
      (T3Vsnd(v1), ins0, funs0)
    end
  //
  | T2Mcons(t1, t2) => let
      val (v1, ins0, funs0) = help(t1, env, ins, funs)
      val (v2, ins1, funs1) = help(t2, env, ins0, funs0)
    in
      (T3Vcons(v1, v2), ins1, funs1)
    end
  | T2Mhead(t1) => let
      val (v1, ins0, funs0) = help(t1, env, ins, funs)
    in
      (T3Vhead(v1), ins0, funs0)
    end
  | T2Mtail(t1) => let
      val (v1, ins0, funs0) = help(t1, env, ins, funs)
    in
      (T3Vtail(v1), ins0, funs0)
    end
  //
  | T2Misnil(t1) => let
      val (v1, ins0, funs0) = help(t1, env, ins, funs)
    in
      (T3Visnil(v1), ins0, funs0)
    end
  //
  | T2Mref_new(t1) => let
      val (v1, ins0, funs0) = help(t1, env, ins, funs)
    in
      (T3Vref_new(v1), ins0, funs0)
    end
  | T2Mref_get(t1) => let
      val (v1, ins0, funs0) = help(t1, env, ins, funs)
    in
      (T3Vref_get(v1), ins0, funs0)
    end
  | T2Mref_set(t1, t2) => let
      val (v1, ins0, funs0) = help(t1, env, ins, funs)
      val (v2, ins1, funs1) = help(t2, env, ins0, funs0)
    in
      (T3Vref_set(v1, v2), ins1, funs1)
    end
  //
  | T2Mann(t1, T2) => help(t1, env, ins, funs)
  )
}

(* ****** ****** *)

fun {a:t@ype}{b:t@ype}
mylist_foreach(l: mylist(a), f: a -<cloref1> void): void =
  case+ l of
  | nil() => ()
  | x :: rest => (f(x); mylist_foreach<a><b>(rest, f))

fun fprint_instructions(f: FILEref, l: t3ins_list): void =
  mylist_foreach(l, lam(x) => (fprint_t3ins(f, x); fprint!(";\n")))

fun print_instructions(l: t3ins_list): void =
  fprint_instructions(stdout_ref, l)

fun fprint_fun(f: FILEref, l: t3fun): void = let
    val T3Fdecl(v, a, body) = l
  in
    fprint!(f, "LV_FUN_DEF(",
       t2var_get_t1var(v),  "_", t2var_get_stamp(v), ", ",
       t2var_get_t1var(a),  "_", t2var_get_stamp(a), ") {\n");
    fprint_instructions(f, body);
    fprint!(f, "}\n");
  end

fun fprint_t3env(f: FILEref, env: t3env): void =
  case+ env of
  | T3Enil() => ()
  | T3Econs(v, e, rest) => (fprint!(f, e, ", "); fprint_t3env(f, rest))

implement print_t3ins(ins) = fprint_t3ins(stdout_ref, ins)

implement fprint_t3ins(f, ins) =
  case+ ins of
  | T3Idecl(v) =>
    fprint!(f, "  struct lamval* ",
      t2var_get_t1var(v),  "_", t2var_get_stamp(v), ";\n")
  | T3Iassign(v, e) =>
     fprint!(f, "  ", t2var_get_t1var(v), "_", t2var_get_stamp(v), " = ", e, ";\n")
  | T3Iift(c, ins1, ins2) => (
      fprint!(f, "  ", "if (lv_as_bool(", c, "))\n  {\n");
      fprint_instructions(f, ins1);
      fprint!(f, "  } else\n  {\n");
      fprint_instructions(f, ins2);
      fprint!(f, "  }\n");
    )
  | T3Icapture(v, env) => (
    fprint!(f, "  struct lamval* ",
      t2var_get_t1var(v),  "_", t2var_get_stamp(v), "[] = {");
    fprint_t3env(f, env);
    fprint!(f, "};\n");
    )
  | T3Iret(e) => fprint!(f, "  return ", e, ";\n")

implement print_t3val(v) = fprint_t3val(stdout_ref, v)

implement fprint_t3val(f, v) =
  case+ v of
  | T3Vvar(v) => fprint!(f, t2var_get_t1var(v), "_", t2var_get_stamp(v))
  | T3Vtmp(v) => fprint!(f, t2var_get_t1var(v), "_", t2var_get_stamp(v))
  | T3Venv(v) => fprint!(f, "lv_env_var(", v, ")")
  | T3Vclos(v1, v2) => fprint!(f, "lv_clos(",
    t2var_get_t1var(v1), "_", t2var_get_stamp(v1), ", ",
    "lv_env_size(", t2var_get_t1var(v2), "_", t2var_get_stamp(v2), "), ",
    t2var_get_t1var(v2), "_", t2var_get_stamp(v2), ")")
  | T3Vfix(v1, v2) => fprint!(f, "lv_fix(",
    t2var_get_t1var(v1), "_", t2var_get_stamp(v1), ", ",
    "lv_env_size(", t2var_get_t1var(v2), "_", t2var_get_stamp(v2), "), ",
    t2var_get_t1var(v2), "_", t2var_get_stamp(v2), ")")
  | T3Vemp() => fprint!(f, "NULL")
  | T3Vint(n) => fprint!(f, "lv_int(", n, ")")
  | T3Vbtf(b) => fprint!(f, "lv_bool(", b, ")")
  | T3Vstr(s) => fprint!(f, "lv_str(", s, ")")
  | T3Vnil() => fprint!(f, "lv_nil()")
  | T3Vopr("+", a :: b :: nil) => fprint!(f, "lv_PLUS(", a, ", ", b, ")")
  | T3Vopr("+", _) => exit(1) // UNREACHABLE
  | T3Vopr("=", a :: b :: nil) => fprint!(f, "lv_EQUAL(", a, ", ", b, ")")
  | T3Vopr("=", _) => exit(1) // UNREACHABLE
  | T3Vopr(_, _) => exit(1) // UNREACHABLE
  | T3Vapp(a, b) => fprint!(f, "lv_APP(", a, ", ", b, ")")
  | T3Vtup(a, b) => fprint!(f, "lv_tup(", a, ", ", b, ")")
  | T3Vfst(a) => fprint!(f, "lv_FST(", a, ")")
  | T3Vsnd(a) => fprint!(f, "lv_SND(", a, ")")
  | T3Vcons(a, b) => fprint!(f, "lv_cons(", a, ", ", b, ")")
  | T3Vhead(a) => fprint!(f, "lv_HEAD(", a, ")")
  | T3Vtail(a) => fprint!(f, "lv_TAIL(", a, ")")
  | T3Visnil(a) => fprint!(f, "lv_ISNIL(", a, ")")
  | T3Vref_new(a) => fprint!(f, "lv_ref(", a, ")")
  | T3Vref_get(a) => fprint!(f, "lv_REF_GET(", a, ")")
  | T3Vref_set(a, b) => fprint!(f, "lv_REF_SET(", a, ", ", b, ")")

