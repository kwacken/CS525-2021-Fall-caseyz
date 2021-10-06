(* ****** ****** *)
(*
Due:
Wednesday
the 6th of October
*)
(* ****** ****** *)
#staload "./lambda0.sats"
(* ****** ****** *)
#include "share/atspre_staload.hats"
(* ****** ****** *)
#include "./../../util/util.dats"
(* ****** ****** *)
//
// Please finish
// the implementation of
// of the function term0_fvset
//
(*
Note that you need to implement
mylist_append and mylist_remove
If you are not clear about what
these functions are supposed to do,
please ask your questions on Piazza
*)
//

fun print_list{n:nat}(l : list(tvar0, n)) = (
  print!("[ ");
  loop(l);
  println!(" ]")
) where {
  fun loop{n:nat}(l : list(tvar0, n)) =
    case+ l of
    | nil() => ()
    | x :: nil() => print!(x)
    | x :: l => (print!(x, ", "); loop(l))
}

fun remove{n:nat}(l : list(tvar0, n), x : tvar0) = loop(l, nil) where {
  fun loop{n:nat}{m:nat}(l : list(tvar0, n), acc : list(tvar0, m)):
    [o:nat | o <= m + n] list(tvar0, o) =
    case+ l of
    | nil() => acc
    | y :: l =>
      if y = x then
        loop(l, acc)
      else
        loop(l, y :: acc)
}

(* ****** ****** *)

extern
fun
term0_fvset(t0: term0): [n:nat] list(tvar0, n)
(*
HX: 20 points
*)

infixr (+) ++
#define ++ append

implement
term0_fvset(t0) =
(
case+ t0 of
//
| T0Mint _ => nil
| T0Mbtf _ => nil
//
| T0Mneg t => term0_fvset(t)
| T0Madd (t1, t2) =>
    term0_fvset(t1) ++ term0_fvset(t2)
| T0Msub (t1, t2) =>
    term0_fvset(t1) ++ term0_fvset(t2)
| T0Mmul (t1, t2) =>
    term0_fvset(t1) ++ term0_fvset(t2)
| T0Mdiv (t1, t2) =>
    term0_fvset(t1) ++ term0_fvset(t2)
//
| T0Milt (t1, t2) =>
    term0_fvset(t1) ++ term0_fvset(t2)
| T0Mile (t1, t2) =>
    term0_fvset(t1) ++ term0_fvset(t2)
| T0Migt (t1, t2) =>
    term0_fvset(t1) ++ term0_fvset(t2)
| T0Mige (t1, t2) =>
    term0_fvset(t1) ++ term0_fvset(t2)
//
| T0Mvar x => x :: nil
| T0Mlam (x, t) => remove(term0_fvset(t), x)
  (* ???? remove(term0_fvset(t), lam(y:tvar0):bool => (y = x)) *)
| T0Mapp (t1, t2) =>
    term0_fvset(t1) ++ term0_fvset(t2)
//
| T0Mfix (f, t) => remove(term0_fvset(t), f)
  (* ???? remove(term0_fvset(t), lam(y:tvar0):bool => (y = f)) *)
//
| T0Mifb (t1, t2, t3) =>
    term0_fvset(t1) ++ term0_fvset(t2) ++ term0_fvset(t3)
)

(* ****** ****** *)

(*
//
HX: 10 points
Please construct a term in LAMBDA0 that
computes the following function fibo:
//
fun
fibo(n: int): int =
if n >= 2 then fibo(n-1)+fibo(n-2) else n
//
*)
extern
val tfibo : term0 // See [tfact] as an example

local
val n = T0Mvar("n")
val fibo = T0Mvar("fibo")
in
val tfibo =
T0Mfix("fibo", T0Mlam("n",
  T0Mifb(T0Mige(n, T0Mint(2)),
         T0Madd(T0Mapp(fibo, T0Msub(n, T0Mint(1))),
                T0Mapp(fibo, T0Msub(n, T0Mint(2)))),
         n)))
end


(* ****** ****** *)
//
(*
HX: 70 points
//
please
implement an interpreter for LAMBDA0
//
fun term0_interp(prgm: term0): term0
//
Note that term0_interp is the same as
term0_eval given during lectures. This problem
asks you to read the code of term0_eval and use
it (mostly, copy/paste it) to implement term0_interp
//
*)
//

extern fun
term0_subst(t : term0, x : tvar0, v : term0): term0

fun term0_interp(t: term0): term0 =
(
case+ t of
| T0Mint _ => t
| T0Mbtf _ => t
//
| T0Mneg t1 => T0Mint(~i) where {
  val t1 = term0_interp(t1)
  val- T0Mint(i) = t1
}
| T0Madd (t1, t2) => T0Mint(i + j) where {
  val t1 = term0_interp(t1)
  val t2 = term0_interp(t2)
  val- T0Mint(i) = t1
  val- T0Mint(j) = t2
}
| T0Msub (t1, t2) => T0Mint(i - j) where {
  val t1 = term0_interp(t1)
  val t2 = term0_interp(t2)
  val- T0Mint(i) = t1
  val- T0Mint(j) = t2
}
| T0Mmul (t1, t2) => T0Mint(i * j) where {
  val t1 = term0_interp(t1)
  val t2 = term0_interp(t2)
  val- T0Mint(i) = t1
  val- T0Mint(j) = t2
}
| T0Mdiv (t1, t2) => T0Mint(i / j) where {
  val t1 = term0_interp(t1)
  val t2 = term0_interp(t2)
  val- T0Mint(i) = t1
  val- T0Mint(j) = t2
}
//
| T0Milt (t1, t2) => T0Mbtf(i < j) where {
  val t1 = term0_interp(t1)
  val t2 = term0_interp(t2)
  val- T0Mint(i) = t1
  val- T0Mint(j) = t2
}
| T0Mile (t1, t2) => T0Mbtf(i <= j) where {
  val t1 = term0_interp(t1)
  val t2 = term0_interp(t2)
  val- T0Mint(i) = t1
  val- T0Mint(j) = t2
}
| T0Migt (t1, t2) => T0Mbtf(i > j) where {
  val t1 = term0_interp(t1)
  val t2 = term0_interp(t2)
  val- T0Mint(i) = t1
  val- T0Mint(j) = t2
}
| T0Mige (t1, t2) => T0Mbtf(i >= j) where {
  val t1 = term0_interp(t1)
  val t2 = term0_interp(t2)
  val- T0Mint(i) = t1
  val- T0Mint(j) = t2
}
//
| T0Mlam _ => t
| T0Mapp (t1, t2) => term0_interp(substed) where {
  val t1 = term0_interp(t1)
  val t2 = term0_interp(t2)
  val- T0Mlam(x, body) = t1
  val substed = term0_subst(body, x, t2)
}
| T0Mfix (f, body) => term0_interp(substed) where {
  val substed = term0_subst(body, f, T0Mfix (f, body))
}
//
| T0Mifb (t1, t2, t3) => (if cond
                          then term0_interp(t2)
                          else term0_interp(t3)) where {
  val- T0Mbtf(cond) = term0_interp(t1)
}
//
| T0Mvar _ => exit(1) where {
    val () = println!("term0_interp: t = ", t)
  }
)

implement term0_subst(t, x, v) =
(
case+ t of
//
| T0Mint _ => t
| T0Mbtf _ => t
//
| T0Mneg (t1) => T0Mneg(t1) where {
  val t1 = term0_subst(t1, x, v)
}
| T0Madd (t1, t2) => T0Madd (t1, t2) where {
  val t1 = term0_subst(t1, x, v)
  val t2 = term0_subst(t2, x, v)
}
| T0Msub (t1, t2) => T0Msub (t1, t2) where {
  val t1 = term0_subst(t1, x, v)
  val t2 = term0_subst(t2, x, v)
}
| T0Mmul (t1, t2) => T0Mmul (t1, t2) where {
  val t1 = term0_subst(t1, x, v)
  val t2 = term0_subst(t2, x, v)
}
| T0Mdiv (t1, t2) => T0Mdiv (t1, t2) where {
  val t1 = term0_subst(t1, x, v)
  val t2 = term0_subst(t2, x, v)
}
//
| T0Milt (t1, t2) => T0Milt (t1, t2) where {
  val t1 = term0_subst(t1, x, v)
  val t2 = term0_subst(t2, x, v)
}
| T0Mile (t1, t2) => T0Mile (t1, t2) where {
  val t1 = term0_subst(t1, x, v)
  val t2 = term0_subst(t2, x, v)
}
| T0Migt (t1, t2) => T0Migt (t1, t2) where {
  val t1 = term0_subst(t1, x, v)
  val t2 = term0_subst(t2, x, v)
}
| T0Mige (t1, t2) => T0Mige (t1, t2) where {
  val t1 = term0_subst(t1, x, v)
  val t2 = term0_subst(t2, x, v)
}
//
| T0Mvar y => if x = y then v else t
| T0Mlam (y, body) =>
   if x = y
   then t
   else T0Mlam (y, term0_subst(body, x, v))
| T0Mapp (t1, t2) => T0Mapp (t1, t2) where {
  val t1 = term0_subst(t1, x, v)
  val t2 = term0_subst(t2, x, v)
}
//
| T0Mfix (f, body) =>
   if x = f
   then t
   else T0Mfix (f, term0_subst(body, x, v))
//
| T0Mifb (t1, t2, t3) => T0Mifb (t1, t2, t3) where {
  val t1 = term0_subst(t1, x, v)
  val t2 = term0_subst(t2, x, v)
  val t3 = term0_subst(t3, x, v)
}
//

)
(* ****** ****** *)

implement print_term0(trm) =
  fprint_term0(stdout_ref, trm)

implement fprint_term0(out, trm) =
(
case+ trm of
//
| T0Mint(i0) =>
  fprint!(out, "T0Mint(", i0, ")")
| T0Mbtf(b0) =>
  fprint!(out, "T0Mbtf(", b0, ")")
//
| T0Mneg(t1) =>
  fprint!(out, "T0Mneg(", t1, ")")
| T0Madd(t1, t2) =>
  fprint!(out, "T0Madd(", t1, "; ", t2)
| T0Msub(t1, t2) =>
  fprint!(out, "T0Msub(", t1, "; ", t2)
| T0Mmul(t1, t2) =>
  fprint!(out, "T0Mmul(", t1, "; ", t2)
| T0Mdiv(t1, t2) =>
  fprint!(out, "T0Mdiv(", t1, "; ", t2)
//
| T0Milt(t1, t2) =>
  fprint!(out, "T0Milt(", t1, "; ", t2)
| T0Mile(t1, t2) =>
  fprint!(out, "T0Mile(", t1, "; ", t2)
| T0Migt(t1, t2) =>
  fprint!(out, "T0Migt(", t1, "; ", t2)
| T0Mige(t1, t2) =>
  fprint!(out, "T0Mige(", t1, "; ", t2)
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
| T0Mifb(t1, t2, t3) =>
  fprint!(out, "T0Mifb(", t1, "; ", t2, "; ", t3, ")")
)

implement main0 () = (
  print!("FV(tfibo): ");
  print_list(term0_fvset(tfibo));
  print!("FV(λ x → y): ");
  print_list(term0_fvset(T0Mlam("x", T0Mvar("y"))));
  loop(5)
) where {
  fun loop(n : int): void =
    if n > 10 then () else
    let
      val app = T0Mapp(tfibo, T0Mint(n))
      val x = term0_interp(app)
    in
      println!("tfibo(", n, ") = ", x);
      loop(n+1)
    end
}

(* end of [assign01.dats] *)
