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

extern fun{a:t@ype}{b:t@ype}
equal{n:nat}(l1 : list(a, n), l2 : list(b, n), f: (a, b) -<cloref1> bool): bool

extern fun{a:t@ype}
remove{n:nat}(l : list(a, n), f: a -<cloref1> bool):
  [m:nat | m <= n] list(a, m)

extern fun{a:t@ype}{b:t@ype}
map{n:nat}(l : list(a, n), f: a -<cloref1> b): list(b, n)

extern fun{a:t@ype}
for_each{n:nat}(l : list(a, n), f: a -<cloref1> void): void

extern fun{a:t@ype}
index{n:nat}{m : nat | m < n}(l : list(a, n), i : int(m)): a

extern fun{a:t@ype}
length{n:nat}(l : list(a, n)): int(n)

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

implement{a}{b} equal(l1, l2, eq) =
  case+ (l1, l2) of
  | (nil(), nil()) => true
  | (x :: l1, y :: l2) => eq(x, y) && equal(l1, l2, eq)
  | (_, _) => false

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

implement{a}{b} map(l, f) =
  case+ l of
  | nil() => nil
  | x :: l => f(x) :: map(l, f)

implement{a} for_each(l, f) =
  case+ l of
  | nil() => ()
  | x :: l => (f(x); for_each(l, f))

implement{a} length(l) = length_helper(l, 0) where {
  fun length_helper{n:nat}{m:nat}
      (l : list(a, n), acc : int(m)): int(m + n) =
    case+ l of
    | nil() => acc
    | _ :: l => length_helper(l, 1 + acc)

}

implement{a} index(l, i) =
  case+ l of
  | x :: l =>
    if i = 0 then
      x
    else
      index(l, i - 1)

#ifdef TESTING
#then
// TODO Add tests
implement main0 () = ()
#endif
