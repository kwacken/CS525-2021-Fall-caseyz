#include "share/atspre_staload.hats"

(* ****** ****** *)
(*
**
** Finding the number
** of bits in int-values
**
*)
(* ****** ****** *)
//
// HX: Sample
// factorial(n) = 1*2*...*n
//
extern
fun factorial : int -> int
//
(* ****** ****** *)
//
// HX: 5 points
// The function int_test should
// return the size of an integer in C
// where the size means the number of bits.
// Note that you should only use comparison
// and addition in the implementation of the
// following function [int_test].
//
extern fun int_test(): int
//
implement int_test(): int = loop(1, 0) where {
  fun loop(total: int, count: int): int =
    if total = 0 then count
    else loop(total + total, count + 1)
}

(* ****** ****** *)
//
// HX: 10 points
// The function [gheep] is defined as follows:
//
fun ghaap(n: int): int =
(
  if (n < 2) then
    n + 1
  else
    n * ghaap(n-1) * ghaap(n-2)
)

//
// Please implement a tail-recursive function gheep
// such thats gheep(n) = ghaap(n) for all integers n
//
extern fun gheep(n: int): int
//

local
  fun fib(n: int): int = loop(n, 0, 1) where {
    fun loop(n: int, a: int, b: int): int =
      if      (n = 0) then a
      else if (n = 1) then b
      else loop(n - 1, b, a + b)
  }

  fun pow(n: int, m: int): int = loop(n, m, 1) where {
    fun loop(n: int, m: int, acc: int): int =
      if (m = 0) then acc else loop(n, m - 1, n * acc)
  }
in
  implement gheep(n: int): int = loop(n, 1, pow(2, fib(n))) where {
    fun loop(n: int, idx: int, acc: int): int =
      if (n = 0) then acc
      else loop(n - 1, idx + 1, pow(n, fib(idx)) * acc)
  }
end



(* ****** ****** *)
//
datatype
intlist =
| intlist_nil of ()
| intlist_cons of (int, intlist)
//
#define nil intlist_nil
#define :: intlist_cons
#define cons intlist_cons
//
(* ****** ****** *)
//
// HX: 15 points
//
// intlist_append returns the concatenation
// of two given integer lists. For instance,
// given xs=(0,2,4) and ys = (1,3,5), then the
// returned list is (0, 2, 4, 1, 3, 5)
// Please give a tail-recursive implementation
// of intlist_append.
//
extern
fun
intlist_append : (intlist, intlist) -> intlist
//

local
  fun intlist_rev(a: intlist): intlist = loop(a, nil) where {
    fun loop(a: intlist, acc: intlist): intlist =
      case a of
      | nil() => acc
      | cons(x, b) => loop(b, cons(x, acc))
  }
in
  implement intlist_append(a, b: intlist): intlist =
    loop(intlist_rev(a), b) where {
      fun loop(a: intlist, acc: intlist): intlist =
        case a of
        | nil() => acc
        | cons(x, b) => loop(b, cons(x, acc))
    }
end

(* ****** ****** *)

fun intlist_eq(a: intlist, b: intlist): bool =
  case a of
  | nil() => (case b of
              | nil() => true
              | cons(_, _) => false)
  | cons(x, a) => (case b of
                   | nil() => false
                   | cons(y, b) => x = y && intlist_eq(a, b))


implement main0 () = (
   println!("int_test = ", int_test());
   println!("ghaap(7) = ", ghaap(7), "; gheep(7) = ", gheep(7));
   if intlist_eq(intlist_append(
                   cons(1, cons(2, cons(3, nil()))),
                   cons(4, cons(5, cons(5, nil())))),
                 cons(1, cons(2, cons(3,
                     cons(4, cons(5, cons(5, nil()))))))) then
     println!("[1, 2, 3] ++ [4, 5, 6] = [1, 2, 3, 4, 5, 6]")
   else
     println!("[1, 2, 3] ++ [4, 5, 6] != [1, 2, 3, 4, 5, 6]")
)

(* end of [assign00.dats] *)
