bool is_constant(int value) {
    return __builtin_constant_p(value);
}

long double precision() {
    return 1.0L;
}
