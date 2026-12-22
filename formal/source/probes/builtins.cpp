int bits(unsigned long mask) {
    return mask ? __builtin_ctzl(mask) + __builtin_popcountl(mask) : 0;
}
