datatype list(a:t@ype+, int) =
| {a:t@ype} nil(a, 0) of ()
| {a:t@ype}{n:nat} cons(a, n+1) of (a, list(a, n))

#define :: cons

extern fun{a:t@ype}
append{n:nat}{m:nat}(l : list(a, n), b : list(a, m)): list(a, n + m)

extern fun{a:t@ype}
reverse{n:nat}(l : list(a, n)): list(a, n)

extern fun{a:t@ype}
contains{n:nat}(l : list(a, n), f: a -<cloref1> bool): bool

extern fun{a:t@ype}
remove{n:nat}(l : list(a, n), f: a -<cloref1> bool):
  [m:nat | m <= n] list(a, m)

(* **** DEFINITIONS **** *)

local
fun{a:t@ype}
rev_onto{n:nat}{m:nat}(l: list(a, n), acc: list(a, m)): list(a, n + m) =
  case+ l of
  | nil() => acc
  | x :: l => rev_onto(l, x :: acc)
in
implement{a} reverse(l) = rev_onto(l, nil)
implement{a} append(l, b) = rev_onto(reverse(l), b)
end

implement{a} contains(l, f) =
  case+ l of
  | nil() => false
  | x :: l => f(x) || contains(l, f)

implement{a} remove(l, f) = loop(l, nil) where {
  fun loop{n:nat}{m:nat}(l : list(a, n), acc : list(a, m)):
    [o:nat | o <= m + n] list(a, o) =
    case+ l of
    | nil() => acc
    | x :: l =>
      if f(x) then
        loop(l, acc)
      else
        loop(l, x :: acc)
}

#ifdef TESTING
#then
// TODO Add tests
implement main0 () = ()
#endif
