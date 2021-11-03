#pragma once

#include <cassert>
#include <cstdio>

struct LambdaValue {
  LambdaValue(bool val_): tag{Tag::BOOL}, val{.bool_val=val_} {}
  LambdaValue(int val_): tag{Tag::INT}, val{.int_val=val_} {}
  LambdaValue(double val_): tag{Tag::DOUBLE}, val{.dbl_val=val_} {}
  LambdaValue(char* val_): tag{Tag::STRING}, val{.str_val=val_} {}

  void print() const {
    switch (this->tag) {
      case Tag::BOOL:
	printf("%s", this->get_bool() ? "true" : "false");
	break;
      case Tag::INT:
	printf("%d", this->get_int());
	break;
      case Tag::DOUBLE:
	printf("%f", this->get_dbl());
	break;
      case Tag::STRING:
	printf("%s", this->get_str());
	break;
    }
  }

  operator bool() const {
    return this->get_bool();
  }

#define OPERATOR(TYPE, OP) \
  inline friend LambdaValue operator OP(LambdaValue lhs, LambdaValue rhs) { \
    return lhs.get_## TYPE() OP rhs.get_ ## TYPE(); }

  OPERATOR(int, %)
  OPERATOR(int, >=)
  OPERATOR(int, <)
  OPERATOR(int, +)
  OPERATOR(int, ==)

#undef OPERATOR

private:
  bool get_bool() const {
    assert(this->tag == Tag::BOOL);
    return this->val.bool_val;
  }

  int get_int() const {
    assert(this->tag == Tag::INT);
    return this->val.int_val;
  }

  double get_dbl() const {
    assert(this->tag == Tag::DOUBLE);
    return this->val.dbl_val;
  }

  char* get_str() const {
    assert(this->tag == Tag::STRING);
    return this->val.str_val;
  }

  enum class Tag {
     BOOL,
     INT,
     DOUBLE,
     STRING
  };

  Tag tag;

  union {
    bool bool_val;
    int int_val;
    double dbl_val;
    char* str_val;
  } val;
};
