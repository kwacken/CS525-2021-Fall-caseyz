(* ****** ****** *)
//
#include
"share/atspre_staload.hats"
//
#staload "./../mylib/mylib.dats"
//
(* ****** ****** *)
//
#staload "./lambda1.dats"
#staload "./lambda2.dats"
//
(* ****** ****** *)

datatype
t2val =
| T2Vemp of ()
| T2Vint of int
| T2Vbtf of bool
| T2Vstr of string
| T2Vref of (ref(t2val))
| T2Vnil of ()
| T2Vcons of (t2val, t2val)
| T2Vtup of (t2val, t2val)
| T2Vlam of (t2var, t2erm, t2env)
| T2Vfix of (t2var, t2var, t2erm, t2env)
and
t2env =
| ENVnil of ()
| ENVcons of (t2var, t2val, t2env)

(* ****** ****** *)

extern
fun
interp0(prgm: t2erm): t2val
extern
fun
interp0_env
(prgm: t2erm, env0: t2env): t2val

(* ****** ****** *)

fun t2env_lookup(x: t2var, env: t2env): t2val =
  case+ env of
  | ENVnil() => exit(1) where {
    val () = println!("Unbound variable", x)
  }
  | ENVcons(y, v, rest) =>
    if t2var_eq(x, y)
    then v else t2env_lookup(x, rest)

implement interp0(prgm) =
  interp0_env(prgm, ENVnil())

implement interp0_env(prgm, env) =
  case+ prgm of
  | T2Memp() => T2Vemp()
  | T2Mint(i) => T2Vint(i)
  | T2Mbtf(b) => T2Vbtf(b)
  | T2Mstr(s) => T2Vstr(s)
  | T2Mvar(x) => t2env_lookup(x, env)
  | T2Mlam(x, _, body) => T2Vlam(x, body, env)
  | T2Mapp(t1, t2) =>
    let
      val v1 = interp0_env(t1, env)
      val v2 = interp0_env(t2, env)
    in
      case- v1 of
      | T2Vlam(x, body, env) =>
        interp0_env(body, ENVcons(x, v2, env))
      | T2Vfix(f, x, body, env) =>
        interp0_env(body, ENVcons(f, v1, ENVcons(x, v2, env)))
    }
  | T2Mlet(x, t1, t2) =>
    interp0_env(t2, ENVcons(x, interp0_env(t1, env), env))
  | T2Mopr(_, _) => exit(1) where {
      val () = println!("No primitive operators defined")
    }
  | T2Mift(t1, t2, t3) => res where {
      val- T2Vbtf(b) = interp0_env(t1, env)
      val res = if b then
          interp0_env(t2, env)
        else
          interp0_env(t3, env)
    }
  | T2Mfix(f, x, _, _, body) => T0Vfix(f, x, body, env)
  | T2Mtup(t1, t2) =>
    T2Vtup(interp0_env(t1, env), interp0_env(t2, env))
  | T2Mfst(t1) => v1 where {
      val- T2Vtup(v1, v2) = interp0_env(t1, env)
    }
  | T2Msnd(t1) => v2 where {
      val- T2Vtup(v1, v2) = interp0_env(t1, env)
    }
  | T2Mann(t1, _) => interp0_env(t1, env)
  | T2Mnil() => T2Vnil()
  | T2Mcons(t1, t2) => T2Vcons(v1, v2) where {
      val v1 = interp0_env(t1, env)
      val v2 = interp0_env(t2, env)
    }
  | T2Misnil(t1) =>
    let
      val v1 = interp0_env(t1, env)
    in (
      case+ v1 of
      | T2Vnil() => T2Vbtf(true)
      | _ => T2Vbtf(false)
    )
   | T2Mhead(t1) => v1 where {
       val- T2Vcons(v1, v2) = interp0_env(t1, env)
     }
   | T2Mtail(t1) => v2 where {
       val- T2Vcons(v1, v2) = interp0_env(t1, env)
     }
   | T2Mref_new(t1) => T2Vref(ref<t2val>(v1)) where {
       val v1 = itnerp0_env(t1, env)
     }
   | T2Mref_get(t1) => !r where {
       val- T2Vref(r) = interp0_env(t1)
     }
   | T2Mref_set(t1, t2) => !r := v2 where {
       val- T2Vref(r) = interp0_env(t1)
       val v2 = interp0_env(t2)
     }


(* end of [lambda2_interp.dats] *)
