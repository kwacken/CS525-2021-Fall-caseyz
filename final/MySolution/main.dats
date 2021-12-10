#include "share/atspre_staload.hats"

#include "./lambda1.dats"
#include "./lambda2.dats"
#include "./lambda3.dats"
#include "./lambda2_interp.dats"
#include "./lambda2_tinfer.dats"

val test0 =
  T1Mlet("x", T1Mann(T1Mref_new(T1Mint(3)), T1Pref(T1Pbas("int"))),
  T1Mlet("inc",
    T1Mlam("ref", myoptn_nil(),
      T1Mref_set(T1Mvar("ref"), T1Mref_get(T1Mvar("x")))),
  T1Mifb(T1Mbtf(true),
         T1Mapp(T1Mvar("inc"), T1Mvar("x")),
         T1Memp())))


val test1 =
  T1Mlet("sum",
    T1Mfix("sum", "x", myoptn_nil(), myoptn_nil(),
      T1Mlam("acc", myoptn_nil(),
        T1Mifb(T1Mopr("=", T1Mvar("x") :: T1Mint(0) :: mylist_nil()),
               T1Memp(),
               T1Mlet("_", T1Mref_set(T1Mvar("acc"),
                                      T1Mopr("+", T1Mvar("x") :: T1Mref_get(T1Mvar("acc")) :: mylist_nil())),
               T1Mapp(T1Mapp(T1Mvar("sum"),
                             T1Mopr("+", T1Mvar("x") :: T1Mint(~1) :: mylist_nil())),
                      T1Mvar("acc")))))),
  T1Mlet("res", T1Mref_new(T1Mint(0)),
  T1Mlet("_", T1Mapp(T1Mapp(T1Mvar("sum"), T1Mint(6)), T1Mvar("res")),
    T1Mvar("res"))))

val test2 =
  T1Mlet("foo", T1Mopr("=", T1Mint(0) :: T1Mint(1) :: nil),
  T1Mifb(T1Mvar("foo"), T1Mnil(), T1Mcons(T1Mint(3), T1Mnil())))



implement main0 () =
  let
    val t0 = trans12(test2)
    val (v, ins) = trans23(t0)
    //val t1 = trans12(test1)
    val e1 = interp0(t0)
  in
    println!(test2);
    println!("==>");
    println!(t0);
    println!("==>");
    print_instructions(ins);
    println!("main: ", v);
    println!("---------------");
    (*
    println!(test1);
    println!("===>");
    println!(t1);
    println!("=e=>");
    println!(e1);
    println!("---------------");
    *)
    println!("Type 0: ", tinfer0(t0));
   // println!("Type 1: ", tinfer0(t1))
  end
