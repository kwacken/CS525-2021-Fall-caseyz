(* ****** ****** *)
#include
"share\
/atspre_staload.hats"
(* ****** ****** *)
#include "./lambda0.dats"
(* ****** ****** *)
(*
//
// HX: 20 points
// Please implement a term
// that test whether a given
// natural number is a prime
// You should use the typechecker
// implemented in Assign03 to
// type-check this implementation
// of 'isprime'.
//
fun
isprime(x: int): bool =
(
if x >= 2 then test(2) else false
) where
{
fun
test(i: int): bool =
if
i < x
then
(if x % i = 0 then false else test(i+1))
else true
}
//
*)
extern
val TMisprime : term0
//
// The term essentially encodes 'isprime'
//

val TMtest : term0 =
  T0Mfix("test", T0Pfun(T0Pbas("int"), T0Pfun(T0Pbas("int"),
                        T0Pbas("bool"))),
  T0Mlam("i", T0Pbas("int"),
    T0Mlam("x", T0Pbas("int"),
    T0Mifb(T0Mopr("<", T0Mvar("i") :: T0Mvar("x") :: nil),
           T0Mifb(T0Mopr("==",
             T0Mopr("%", T0Mvar("i") :: T0Mvar("x") :: nil)
             :: T0Mint(0) :: nil),
                  T0Mbtf(false),
                  T0Mapp(T0Mapp(T0Mvar("test"),
                         T0Mopr("+", T0Mvar("i") :: T0Mint(1) :: nil)),
                         T0Mvar("x"))),
           T0Mbtf(false)))))

val TMisprime =
  T0Mlam("x", T0Pbas("int"),
    T0Mifb(T0Mopr(">=", T0Mvar("x") :: T0Mint(2) :: nil),
           T0Mapp(T0Mapp(TMtest, T0Mint(2)), T0Mvar("x")),
           T0Mbtf(false)))

implement main0 () = try
    println!(term0_teval0(TMisprime))
  with ~TypeError(g, e, t) => (
    println!("Got: ", g, "; expected: ", e);
    println!("term: ", t)
    )


(* ****** ****** *)
(*
//
// HX: 20 points
// Please implement 'isprime' in C using
// the boxed data representation covered
// in the lectures on 10/27 and 10/29.
//
*)
(* ****** ****** *)

(* end of [assign04.dats] *)
