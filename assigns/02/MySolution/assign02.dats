(* ****** ****** *)
#include "./lambda0.dats"
(* ****** ****** *)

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
  | T0Mlam(x1, t2) =>
    fprint!(out, "T0Mlam(", x1, "; ", t2, ")")
  | T0Mapp(t1, t2) =>
    fprint!(out, "T0Mapp(", t1, "; ", t2, ")")
  //
  | T0Mfix(f1, t2) =>
    fprint!(out, "T0Mlam(", f1, "; ", t2, ")")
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

implement print_tval0(v0) =
  fprint_tval0(stdout_ref, v0)
implement fprint_tval0(out, v0) = (
  case v0 of
  | T0Vint(i0) => fprint!(out, "T0Vint(", i0, ")")
  | T0Vbtf(b0) => fprint!(out, "T0Vbtf(", b0, ")")
  | T0Vtup(l0) => (
    fprint!(out, "T0Vtup(");
    for_each(l0, lam(x) => (fprint_tval0(out, x); fprint!(out, "; ")));
    fprint!(out, ")")
    )
  | T0Vlam(t0, _) => fprint!(out, "T0Vlam(", t0, ")")
  | T0Vfix(t0, _) => fprint!(out, "T0Vfix(", t0, ")")
)

(* ****** ****** *)

implement term0_subst (t, x, v) = (
  case+ t of
  | T0Mint _ => t
  | T0Mbtf _ => t
  //
  | T0Mvar(y) =>
    if x = y then v else t
  | T0Mlam(y, t) =>
    if x = y then
      t
    else
      T0Mlam(y, term0_subst(t, x, v))
  | T0Mapp(t1, t2) =>
    T0Mapp(term0_subst(t1, x, v), term0_subst(t2, x, v))
  //
  | T0Mfix(f1, t2) =>
    if x = f1
    then t else T0Mfix(f1, term0_subst(t2, x, v))
  //
  | T0Mtup(l) =>
    T0Mtup(map(l, lam(t) => term0_subst(t, x, v)))
  | T0Msel(t1, t2) =>
    T0Msel(term0_subst(t1, x, v), term0_subst(t2, x, v))
  //
  | T0Mopr(nm, ts) =>
    T0Mopr(nm, map(ts, lam(t1) => term0_subst(t1, x, v)))
  //
  | T0Mifb(t1, t2, t3) =>
    T0Mifb(term0_subst(t1, x, v), term0_subst(t2, x, v), term0_subst(t3, x, v))
)

(* ****** ****** *)

fun print_env(env : tenv0): void =
  case+ env of
  | ENVnil() => ()
  | ENVcons(x, v, env) => (
      print!(x, ":", v, "; ");
      print_env(env)
    )

overload print with print_env

implement get_env(env, x) =
  case+ env of
  | ENVnil() => exit(1) where {
      val () = println!(x, " is unbound in enviroment ", env)
    }
  | ENVcons(y, v, env) =>
    if x = y then
      v
    else
      get_env(env, x)

implement term0_eval0(prgm) = term0_eval1(prgm, ENVnil())

implement term0_eval1(t, env) = (
  case+ t of
  //
  | T0Mint(i) => T0Vint(i)
  | T0Mbtf(b) => T0Vbtf(b)
  //
  | T0Mvar(x) => get_env(env, x)
  | T0Mlam(_, _) => T0Vlam(t, env)
  //
  | T0Mapp(t1, t2) =>
    let
      val v1 = term0_eval1(t1, env)
      val v2 = term0_eval1(t2, env)
    in
      case- v1 of
      | T0Vlam(tlam, env1) =>
        let
          val-
          T0Mlam(x1, t1bd) = tlam
        in
          term0_eval1(t1bd, ENVcons(x1, v2, env1))
        end
      | T0Vfix(tfix, env1) =>
        let
          val- T0Mfix(f1, tdef) = tfix
          val- T0Mlam(x1, t1bd) = tdef
        in
          term0_eval1(t1bd, ENVcons(x1, v2, ENVcons(f1, v1, env1)))
        end
    end
  //
  | T0Mfix(f1, tdef) =>
    T0Vlam(tdef, ENVcons(f1, T0Vfix(t, env), env))
  //
  | T0Mtup(t) => T0Vtup(map(t, lam(x) => term0_eval1(x, env)))
  | T0Msel(t1, t2) => let
        val- T0Vtup(l) = term0_eval1(t1, env)
        val- T0Vint(i) = term0_eval1(t2, env)
        val len = length(l)
      in
        case+ (g1int_gte(i, 0), g1int_lt(i, len)) of
        | (true, true) => index(l, i)
        | (_, _) => exit(1) where {
            val () = println!("bad index on tuple: ", T0Vtup(l), " @ ", i)
          }
    end
  //
  // XXX This section is rather absurd, is there a way to abstract this properly?
  // Also, getting a weird type error on let-matching, hence "breakdown"
  | T0Mopr(nm, ts) =>
    let
      val vs = map(ts, lam(t1) => term0_eval1(t1, env))
    in
      case+ nm of
      | "+" => (
        case+ g1int_eq(length(vs), 2) of
        | true => T0Vint(g1int_add(i1, i2)) where {
            fun breakdown(v : tval0): Int = (
             case- v of
             | T0Vint(i) => i
            )
            val i1 = breakdown(index(vs, 0))
            val i2 = breakdown(index(vs, 1))
          }
        | false => exit(1) where {
            val () = println!(nm, " expects 2 arguments")
          }
        )
      | "*" => (
        case+ g1int_eq(length(vs), 2) of
        | true => T0Vint(g1int_mul(i1, i2)) where {
            fun breakdown(v : tval0): Int = (
             case- v of
             | T0Vint(i) => i
            )
            val i1 = breakdown(index(vs, 0))
            val i2 = breakdown(index(vs, 1))
          }
        | false => exit(1) where {
            val () = println!(nm, " expects 2 arguments")
          }
        )
      | "==" => (
        case+ g1int_eq(length(vs), 2) of
        | true => T0Vbtf(i1 = i2) where {
            fun breakdown(v : tval0): Int = (
             case- v of
             | T0Vint(i) => i
            )
            val i1 = breakdown(index(vs, 0))
            val i2 = breakdown(index(vs, 1))
          }
        | false => exit(1) where {
            val () = println!(nm, " expects 2 arguments")
          }
        )
      | "++" => (
        case+ g1int_eq(length(vs), 2) of
        | true => T0Vtup(append(l1, l2)) where {
            fun breakdown(v : tval0): [n:nat] list(tval0, n) = (
             case- v of
             | T0Vtup(l) => l
            )
            val l1 = breakdown(index(vs, 0))
            val l2 = breakdown(index(vs, 1))
          }
        | false => exit(1) where {
            val () = println!(nm, " expects 2 arguments")
          }
        )
      | "len" => (
        case+ g1int_eq(length(vs), 1) of
        | true => T0Vint(i) where {
            fun breakdown(v : tval0): Int = (
             case- v of
             | T0Vtup(l) => length(l)
            )
            val i = breakdown(index(vs, 0))
          }
        | false => exit(1) where {
            val () = println!(nm, " expects 1 arguments")
          }
        )
      | "cdr" => (
        case+ g1int_eq(length(vs), 1) of
        | true => T0Vtup(l) where {
            fun breakdown(v : tval0): [n:nat] list(tval0, n) = (
             case- v of
             | T0Vtup(x :: l) => l
            )
            val l = breakdown(index(vs, 0))
          }
        | false => exit(1) where {
            val () = println!(nm, " expects 1 arguments")
          }
        )
      | _ (*unknown operator*) =>
        exit(1) where
        {
        val () = println!("term0_eval1: T0Mopr: nm = ", nm)
        }
    end
  //
  | T0Mifb(t1, t2, t3) =>
    let
      val v1 = term0_eval1(t1, env)
    in
      case- v1 of
      | T0Vbtf(b0) =>
        if b0 then term0_eval1(t2, env) else term0_eval1(t3, env)
    end
  //
)


(* ****** ****** *)

fun fact_helper(acc : int, n : int): int =
  if n = 0 then acc else fact_helper(acc * n, n - 1)

fun fact: int -> int = lam(n) => fact_helper(1, n)


val term0_fact_trec_helper: term0 =
  T0Mfix("fact_helper",
    T0Mlam("acc",
      T0Mlam("n",
        T0Mifb(T0Mopr("==", T0Mvar("n") :: T0Mint(0) :: nil),
               T0Mvar("acc"),
               T0Mapp(
                 T0Mapp(T0Mvar("fact_helper"),
                        T0Mopr("*", T0Mvar("acc") :: T0Mvar("n") :: nil)),
                 T0Mopr("+", T0Mvar("n") :: T0Mint(~1) :: nil))))))

val term0_fact_trec: term0 =
  T0Mlam("n",
    T0Mapp(T0Mapp(term0_fact_trec_helper, T0Mint(1)), T0Mvar("n")))

(* ****** ****** *)

val term0_tuple_map: term0 =
  T0Mlam("f",
    T0Mfix("loop",
      T0Mlam("tup",
        T0Mifb(T0Mopr("==", T0Mopr("len", T0Mvar("tup") :: nil) :: T0Mint(0) :: nil),
               T0Mtup(nil),
               T0Mopr("++",
                 T0Mtup(T0Mapp(T0Mvar("f"), T0Msel(T0Mvar("tup"), T0Mint(0))) :: nil)
               :: T0Mapp(T0Mvar("loop"), T0Mopr("cdr", T0Mvar("tup") :: nil)) :: nil)))))

(* ****** ****** *)

#define n 5

implement main0 () = (
  println!("Fact(", n, ") = ", fact(n));
  println!("Fact(", n, ") = ", term0_eval0(T0Mapp(term0_fact_trec, T0Mint(n))));

  let
    val add1 = T0Mlam("x", T0Mopr("+", T0Mvar("x") :: T0Mint(1) :: nil))
    val tup  = T0Mtup(T0Mint(1) :: T0Mint(2) :: T0Mint(3) :: nil)
  in
    println!(tup);
    println!(" ==> ");
    println!(term0_eval0(T0Mapp(T0Mapp(term0_tuple_map, add1), tup)))
  end
)

