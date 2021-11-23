(* ****** ****** *)
//
#include
"share/atspre_staload.hats"
//
#staload "./../../mylib/mylib.dats"
//
(* ****** ****** *)
//
#staload "./lambda1.dats"
#staload "./lambda2.dats"
//
(* ****** ****** *)

datatype
t2ctx =
| CTXnil of ()
| CTXcons of (t2var, t1ype, t2ctx)

(* ****** ****** *)

val T1Pemp = T1Pbas("emp") // for void
//
val T1Pint = T1Pbas("int") // for ints
val T1Pbtf = T1Pbas("btf") // for bools
val T1Pstr = T1Pbas("str") // for strings

(* ****** ****** *)

extern
fun
tinfer0(prgm: t2erm): t1ype
extern
fun
tinfer0_env
(prgm: t2erm, ctx0: t2ctx): t1ype

(* ****** ****** *)

extern fun t1ype_occurs(t1ype, t1xyz): bool
extern fun t1ype_eval(t1ype): t1ype
extern fun t1ype_unify(t1ype, t1ype): int
extern fun t1ype_unify_ext1(t1ype, t1ype): int
extern fun t1ype_unify_ext2(t1ype, t1ype): int
extern fun t1ype_unify_main(t1ype, t1ype): int

implement t1ype_occurs(T1, X2) =
  case+ T1 of
  | T1Pext(X1) => t1xyz_equal(X1, X2)
  | T1Pbas(_) => false
  | T1Plst(T1) => t1ype_occurs(T1, X2)
  | T1Pref(T1) => t1ype_occurs(T1, X2)
  | T1Pfun(T1, T2) =>
      t1ype_occurs(T1, X2) || t1ype_occurs(T2, X2)
  | T1Ptup(T1, T2) =>
      t1ype_occurs(T1, X2) || t1ype_occurs(T2, X2)

implement t1ype_eval(T1) =
  case+ T1 of
  | T1Pext(X1) =>
    (case+ t1xyz_get_t1ype(X1) of
     | myoptn_nil() => T1
     | myoptn_cons(T1) => t1ype_eval(T1))
  | _ => T1

implement t1ype_unify(T1, T2) =
  let
    val T1 = t1ype_eval(T1)
    val T2 = t1ype_eval(T2)
  in
    case+ (T1, T2) of
    | (T1Pext _, _) => t1ype_unify_ext1(T1, T2)
    | (_, T1Pext _) => t1ype_unify_ext2(T1, T2)
    | (_, _)        => t1ype_unify_main(T1, T2)
  end

implement t1ype_unify_ext1(T1, T2) =
  let
    val- T1Pext(X1) = T1
  in
    if t1ype_occurs(T2, X1)
    then (case+ T2 of
          | T1Pext _ => 0
          | _ => 1)
    else (t1xyz_set_t1ype(X1, T2); 0)
  end

implement t1ype_unify_ext2(T1, T2) =
  t1ype_unify_ext1(T2, T1)

implement t1ype_unify_main(T1, T2) =
  (case+ (T1, T2) of
   | (T1Pbas(B1), T1Pbas(B2)) =>
      if B1 = B2 then 0 else 1
   | (T1Plst(L1), T1Plst(L2)) => t1ype_unify(L1, L2)
   | (T1Pref(R1), T1Pref(R2)) => t1ype_unify(R1, R2)
   | (T1Pfun(A1, B1), T1Pfun(A2, B2)) =>
       t1ype_unify(A1, A2) + t1ype_unify(B1, B2)
   | (T1Ptup(A1, B1), T1Ptup(A2, B2)) =>
       t1ype_unify(A1, A2) + t1ype_unify(B1, B2)
   | (_, _) => 1)

fun t2ctx_lookup(x: t2var, ctx: t2ctx): t1ype =
  case+ ctx of
  | CTXnil() => exit(1) where {
    val () = println!("Unbound variable ", x)
  }
  | CTXcons(y, ty, rest) =>
    if t2var_equal(x, y)
    then ty
    else t2ctx_lookup(x, rest)

implement tinfer0(prgm) =
  tinfer0_env(prgm, CTXnil())

implement tinfer0_env(prgm, ctx0) =
  case+ prgm of
  | T2Memp() => T1Pemp
  | T2Mint(_) => T1Pint
  | T2Mbtf(_) => T1Pbtf
  | T2Mstr(_) => T1Pstr
  //
  | T2Mvar(x) => t2ctx_lookup(x, ctx0)
  //
  | T2Mlam(x, ty_opt, body) =>
    let
      val arg_ty =
        (case+ ty_opt of
         | myoptn_nil() => t1ype_new_ext()
         | myoptn_cons(ty) => ty)
      val res_ty = tinfer0_env(body, CTXcons(x, arg_ty, ctx0))
    in
      T1Pfun(t1ype_eval(arg_ty), t1ype_eval(res_ty))
    end
  | T2Mapp(t1, t2) =>
    let
      val T1 = tinfer0_env(t1, ctx0)
      val T2 = tinfer0_env(t2, ctx0)
      val-00 = t1ype_unify(T1, t1ype_new_fun())
    in
      case- t1ype_eval(T1) of
      | T1Pfun(T11, T12) =>
        T12 where { val-00 = t1ype_unify(T11, T2) }
    end
  //
  | T2Mlet(x, t1, t2) => let
      val T1 = tinfer0_env(t1, ctx0)
      val T2 = tinfer0_env(t2, CTXcons(x, T1, ctx0))
    in
      T2
    end
  | T2Mopr("+", t1 :: t2 :: mylist_nil()) => let
      val T1 = tinfer0_env(t1, ctx0)
      val T2 = tinfer0_env(t2, ctx0)
      val-00 = t1ype_unify(T1, T1Pint)
      val-00 = t1ype_unify(T2, T1Pint)
    in
      T1Pint
    end
  | T2Mopr("=", t1 :: t2 :: mylist_nil()) => let
      val T1 = tinfer0_env(t1, ctx0)
      val T2 = tinfer0_env(t2, ctx0)
      val-00 = t1ype_unify(T1, T1Pint)
      val-00 = t1ype_unify(T2, T1Pint)
    in
      T1Pbtf
    end
  | T2Mopr(_, _) => exit(1)
    where { val () = println!("Operator not implemented") }
  //
  | T2Mift(t1, t2, t3) => let
      val T1 = tinfer0_env(t1, ctx0)
      val-00 = t1ype_unify(T1, T1Pbtf)
      val T2 = tinfer0_env(t2, ctx0)
      val T3 = tinfer0_env(t3, ctx0)
    in
      T2 where { val-00 = t1ype_unify(T2, T3) }
    end
  | T2Mfix(f, x, arg_ty_opt, res_ty_opt, body) =>
    let
      val arg_ty =
        (case+ arg_ty_opt of
         | myoptn_nil() => t1ype_new_ext()
         | myoptn_cons(ty) => ty)
      val res_ty =
        (case+ res_ty_opt of
         | myoptn_nil() => t1ype_new_ext()
         | myoptn_cons(ty) => ty)
      val fun_ty = T1Pfun(arg_ty, res_ty)
      val res_infered =
        tinfer0_env(body,
          CTXcons(f, fun_ty,
             CTXcons(x, arg_ty, ctx0)))
      val-00 = t1ype_unify(res_ty, res_infered)
    in
      T1Pfun(arg_ty, res_ty)
    end
  //
  | T2Mtup(t1, t2) => let
      val T1 = tinfer0_env(t1, ctx0)
      val T2 = tinfer0_env(t2, ctx0)
    in
      T1Ptup(T1, T2)
    end
  | T2Mfst(t1) => let
      val- T1Ptup(T1, _) = t1ype_eval(tinfer0_env(t1, ctx0))
    in
      T1
    end
  | T2Msnd(t1) => let
      val- T1Ptup(_, T2) = t1ype_eval(tinfer0_env(t1, ctx0))
    in
      T2
    end
  //
  | T2Mann(t1, ty) => ty
  //
  | T2Mnil() => t1ype_new_ext()
  | T2Mcons(t1, t2) => let
      val T1 = tinfer0_env(t1, ctx0)
      val T2 = tinfer0_env(t2, ctx0)
      val-00 = t1ype_unify(T2, T1Plst(t1ype_new_ext()))
      val-00 = t1ype_unify(T1, T2)
    in
      T1Plst(T1)
    end
  | T2Misnil(t1) => let
      val T1 = tinfer0_env(t1, ctx0)
      val-00 = t1ype_unify(T1, T1Plst(t1ype_new_ext()))
    in
      T1Pbtf
    end
  | T2Mhead(t1) => let
      val T1 = tinfer0_env(t1, ctx0)
      val-00 = t1ype_unify(T1, T1Plst(t1ype_new_ext()))
      val- T1Plst(T2) = t1ype_eval(T1)
    in
      T2
    end
  | T2Mtail(t1) => let
      val T1 = tinfer0_env(t1, ctx0)
      val-00 = t1ype_unify(T1, T1Plst(t1ype_new_ext()))
    in
      T1
    end
  //
  | T2Mref_new(t1) => T1Pref(tinfer0_env(t1, ctx0))
  | T2Mref_get(t1) => let
      val T1 = tinfer0_env(t1, ctx0)
      val-00 = t1ype_unify(T1, T1Pref(t1ype_new_ext()))
      val- T1Pref(T2) = t1ype_eval(T1)
    in
      T2
    end
  | T2Mref_set(t1, t2) => let
      val T1 = tinfer0_env(t1, ctx0)
      val T2 = tinfer0_env(t2, ctx0)
      val-00 = t1ype_unify(T1, T1Pref(t1ype_new_ext()))
      val- T1Pref(T3) = t1ype_eval(T1)
      val-00 = t1ype_unify(T2, T3)
    in
      T1Pemp
    end

(* end of [lambda2_tinfer.dats] *)
