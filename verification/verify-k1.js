"use strict";
const block = [3, 10, 11, 6, 1, 2];
const f = n => block[(n - 1) % 6] + 6 * Math.floor((n - 1) / 6);
for (let n = 1; n <= 6; ++n) {
  const lhs = f(f(n)), rhs = f(n + 1) + 1;
  if (lhs !== rhs || f(n) < 1) throw Error("certificate failed");
  console.log(n, f(n), lhs, rhs);
}
