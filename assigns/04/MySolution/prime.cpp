#include "lambda.hpp"

LambdaValue test(LambdaValue i, LambdaValue x) {
  if (i < x) {
    if ((x % i) == LambdaValue{0}) {
      return false;
    } else {
      return test(i + LambdaValue{1}, x);
    }
  } else {
    return true;
  }
}

LambdaValue isprime(LambdaValue x) {
  return (x >= LambdaValue{2})
    ? test(LambdaValue{2}, x)
    : LambdaValue{false};
}

int main() {
  LambdaValue x{12};
  LambdaValue y{7};
  x.print(); printf(": "); isprime(x).print();
  printf("\n");
  y.print(); printf(": "); isprime(y).print();
  printf("\n");
  return 0;
}
