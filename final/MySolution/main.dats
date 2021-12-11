#include "share/atspre_staload.hats"

#include "./lambda1.dats"
#include "./lambda2.dats"
#include "./lambda3.dats"
#include "./lambda2_interp.dats"
#include "./lambda2_tinfer.dats"


val test1 =
  T1Mlet("mult",
    T1Mlam("x", myoptn_nil(), T1Mfix("mult", "y", myoptn_nil(), myoptn_nil(),
      T1Mifb(T1Mopr("=", T1Mvar("y") :: T1Mint(0) :: nil),
             T1Mint(0),
             T1Mopr("+", T1Mvar("x") ::
              T1Mapp(T1Mvar("mult"),
               T1Mopr("+", T1Mvar("y") :: T1Mint(~1) :: nil)) :: nil)))),
  T1Mlet("fact",
    T1Mfix("fact", "n", myoptn_nil(), myoptn_nil(),
      T1Mifb(T1Mopr("=", T1Mvar("n") :: T1Mint(0) :: nil),
             T1Mint(1),
             T1Mapp(T1Mapp(T1Mvar("mult"), T1Mvar("n")),
                    T1Mapp(T1Mvar("fact"), T1Mopr("+", T1Mvar("n") :: T1Mint(~1) :: nil))))),
  T1Mapp(T1Mvar("fact"), T1Mint(8))))

implement main0 () =
  let
    val t0 = trans12(test1)
    val (v, ins, funs) = trans23(t0)
  in
    println!("#include \"runtime.h\"\n");
    mylist_foreach(funs, lam(f) => fprint_fun(stdout_ref, f));
    println!("int main() {");
    print_instructions(ins);
    println!("  lv_print(", v, "); printf(\"\\n\");\n}\n");
  end
