(* ****** ****** *)
#include
"share/atspre_staload.hats"
(* ****** ****** *)
//
#include
"./../../util/util.dats"
//
(* ****** ****** *)
//
// Total points: 100 points
//
(* ****** ****** *)
typedef tnam0 = string
(* ****** ****** *)

datatype
type0 =
| T0Pbas of tnam0
| T0Pfun of
  ( type0(*arg*)
  , type0(*res*))
| {n:nat} T0Ptup of list(type0, n)

(* ****** ****** *)
typedef tvar0 = string
typedef topr0 = string
(* ****** ****** *)

datatype
tctx0 =
| CTXnil of ()
| CTXcons of (tvar0, type0, tctx0)

(* ****** ****** *)
//
datatype term0 =
//
| T0Mint of int // integers
| T0Mbtf of bool // booleans
//
| T0Mvar of tvar0 // variable/name
//
| T0Mlam of
  (tvar0, type0, term0) // abstraction
//
| T0Mapp of (term0, term0) // application
//
| T0Mfix of (tvar0, type0, term0)
//
| {n:nat} T0Mtup of list(term0, n)
//
| {n:nat} T0Msel of (term0(*tup*), int(n)(*prj*))
//
| {n:nat} T0Mopr of (topr0, list(term0, n)(*arg*))
//
| T0Mifb of
  (term0(*test*), term0(*then*), term0(*else*))
//
(* ****** ****** *)

extern
fun print_type0: (type0) -> void
extern
fun fprint_type0 (out: FILEref, ty: type0): void

overload print with print_type0
overload fprint with fprint_type0

extern
fun print_term0: (term0) -> void
extern
fun fprint_term0 (out: FILEref, trm: term0): void

overload print with print_term0
overload fprint with fprint_term0

(* ****** ****** *)

exception TypeError of (type0(*got*), type0(*expected*), term0)

extern fun term0_teval0 (prgm: term0): type0
extern fun term0_teval1 (prgm: term0, ctx0: tctx0): type0
//
(* ****** ****** *)

fun tctx0_lookup(x: tvar0, ctx: tctx0): type0 =
  case- ctx of
  | CTXcons(y, t, ctx) => if y = x then t else tctx0_lookup(x, ctx)

fun type0_eq(t1: type0, t2: type0): bool =
  case (t1, t2) of
  | (T0Pbas(n1), T0Pbas(n2)) => n1 = n2
  | (T0Pfun(a1, b1), T0Pfun(a2, b2)) => type0_eq(a1, a2) && type0_eq(b1, b2)
  | (T0Ptup(l1), T0Ptup(l2)) => (
    case+ g1int_eq(length(l1), length(l2)) of
    | true => equal(l1, l2, lam(x, y) => type0_eq(x, y))
    | false => false)
  | (_, _) => false

fun is_base(t: term0, s:string, ctx: tctx0): void =
  let val ty = term0_teval1(t, ctx) in
    if (~type0_eq(ty, T0Pbas(s)))
    then $raise TypeError(ty, T0Pbas(s), t)
  end

implement term0_teval0(prgm: term0): type0 =
  term0_teval1(prgm, CTXnil())

implement term0_teval1(t: term0, ctx: tctx0): type0 =
  case+ t of
  | T0Mint(_) => T0Pbas("int")
  | T0Mbtf(_) => T0Pbas("bool")
  | T0Mvar(x) => tctx0_lookup(x, ctx)
  | T0Mlam(x, a, t) => T0Pfun(a, term0_teval1(t, CTXcons(x, a, ctx)))
  | T0Mapp(t1, t2) => let
      val- T0Pfun(a1, b) = term0_teval1(t1, ctx)
      val a2 = term0_teval1(t2, ctx)
    in
      if type0_eq(a1, a2) then
        b
      else
        $raise TypeError(a2, a1, T0Mapp(t1, t2))
    end
  | T0Mfix(f, a1, t) => let
      val a2 = term0_teval1(t, CTXcons(f, a1, ctx))
    in
      if type0_eq(a1, a2) then
        a1
      else
        $raise TypeError(a1, a2, T0Mfix(f, a1, t))
    end
  | T0Mtup(l) => T0Ptup(map(l, lam(x) => term0_teval1(x, ctx)))
  | T0Msel(t, i) => let
      val- T0Ptup(a) = term0_teval1(t, ctx)
    in
      case+ g1int_lt(i, length(a)) of
      | true => index(a, i)
      | false => exit(1) where {
        val () = println!("incorrect tuple index: ", t, "@", i)
      }
    end
  | T0Mopr(o, l) => (
    case+ (o, l) of
    | ("*", x :: y :: nil) => (
        is_base(x, "int", ctx);
        is_base(y, "int", ctx);
        T0Pbas("int")
      )
    | ("*", _) => exit(1) where {
        val () = println!("arity error, * excepts 2 args")
      }
    | ("+", x :: y :: nil) => (
        is_base(x, "int", ctx);
        is_base(y, "int", ctx);
        T0Pbas("int")
      )
    | ("+", _) => exit(1) where {
        val () = println!("arity error, + excepts 2 args")
      }
    | ("==", x :: y :: nil) => (
        is_base(x, "int", ctx);
        is_base(y, "int", ctx);
        T0Pbas("bool")
      )
    | ("==", _) => exit(1) where {
        val () = println!("arity error, == excepts 2 args")
      }
    | (x, _) => exit(1) where {
        val () = println!("unknown operator ", x)
      }
    )
  | T0Mifb(t0, t1, t2) => let
      val c1 = term0_teval1(t0, ctx)
      val a1 = term0_teval1(t1, ctx)
      val a2 = term0_teval1(t2, ctx)
    in
    case (type0_eq(c1, T0Pbas("bool")), type0_eq(a1, a2)) of
    | (true, true) => a2
    | (false, _)   => $raise TypeError(c1, T0Pbas("bool"), t)
    | (_, false)   => $raise TypeError(a1, a2, t)
    end

(* ****** ****** *)

implement print_type0(ty) =
  fprint_type0(stdout_ref, ty)

implement fprint_type0(out, ty) =
  case+ ty of
  | T0Pbas(x) => fprint!(out, x)
  | T0Pfun(x, y) => fprint!(out, "(", x, " => ", y, ")")
  | T0Ptup(l) => (
      fprint(out, "(");
      for_each(l, lam(x) =>
        (fprint_type0(out, x);
         fprint(out, "*")));
      fprint(out, ")"))

implement print_term0(trm) =
  fprint_term0(stdout_ref, trm)
implement fprint_term0(out, trm) = (
  case+ trm of
  //
  | T0Mint(i0) =>
    fprint!(out, "T0Mint(", i0, ")")
  | T0Mbtf(b0) =>
    fprint!(out, "T0Mbtf(", b0, ")")
  //
  | T0Mvar(x0) =>
    fprint!(out, "T0Mvar(", x0, ")")
  | T0Mlam(x, t, t2) =>
    fprint!(out, "T0Mlam(", x, ": ", t, "; ", t2, ")")
  | T0Mapp(t1, t2) =>
    fprint!(out, "T0Mapp(", t1, "; ", t2, ")")
  //
  | T0Mfix(f1, t, t2) =>
    fprint!(out, "T0Mlam(", f1, ": ", t, "; ", t2, ")")
  //
  | T0Mtup(l) => (
    fprint!(out, "T0Mtup(");
    for_each(l, lam(x) => (fprint_term0(out, x); fprint!(out, "; ") ));
    fprint!(out, ")")
    )
  | T0Msel(t1, t2) =>
    fprint!(out, "T0Msel(", t1, "; ", t2, ")")
  //
  | T0Mopr(nm, ts) =>
    fprint!(out, "T0Mopr(", nm, "; ", "...", ")")
  //
  | T0Mifb(t1, t2, t3) =>
    fprint!(out, "T0Mifb(", t1, "; ", t2, "; ", t3, ")")
)

(* ****** ****** *)

val int_type = T0Pbas("int")

val term0_fact_trec_helper: term0 =
  T0Mfix("fact_helper", T0Pfun(int_type, T0Pfun(int_type, int_type)),
    T0Mlam("acc", int_type,
      T0Mlam("n", int_type,
        T0Mifb(T0Mopr("==", T0Mvar("n") :: T0Mint(0) :: nil),
               T0Mvar("acc"),
               T0Mapp(
                 T0Mapp(T0Mvar("fact_helper"),
                        T0Mopr("*", T0Mvar("acc") :: T0Mvar("n") :: nil)),
                 T0Mopr("+", T0Mvar("n") :: T0Mint(~1) :: nil))))))

val term0_fact_trec: term0 =
  T0Mlam("n", int_type,
    T0Mapp(T0Mapp(term0_fact_trec_helper, T0Mint(1)), T0Mvar("n")))

(* ****** ****** *)

implement main0 () = try
    println!(term0_teval0(term0_fact_trec))
  with ~TypeError(g, e, t) => (
    println!("Got: ", g, "; expected: ", e);
    println!("term: ", t)
    )



(* end of [lambda0.dats] *)
