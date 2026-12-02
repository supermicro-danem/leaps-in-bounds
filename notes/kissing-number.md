# Kissing numbers

## Integer reconstructions

- [Dimension 14, 1932 vectors](../certificates/kissing-number/kissing-number-14-lower-1932.yml).
  Section 5.5 of ganzhinov-2022 pairs orthogonal roots within nine cross
  polytopes in E7. Use the coordinate axes for one cross polytope and
  partition the nonaxial roots using coordinate sign changes on a frame
  supported on the complements of the seven Fano lines. For shifts 0 to 6
  of the zero-based support (2, 4, 5, 6), take directions 0, 1, 2, 7, 0, 2,
  and 6 from the lexicographically ordered sign patterns on each support
  with first sign positive. Change signs on the coordinate sets {2, 4, 5},
  {2, 3, 4, 6}, and {1, 3, 4}, independently, to get the eight frames.
  The four phases of the complex pairs are among the ordered signed pairs. After
  adding the diagonal E7 and axial D7 copies, one common scale makes the
  realified coordinates integers.
- [Dimension 15, 2564 vectors](../certificates/kissing-number/kissing-number-15-lower-2564.yml).
  The five layers of leech-sloane-1971, Section 4.3, give the bound announced in
  leech-sloane-1970. Use the binary columns 2 through 15 alongside an overall
  parity check for the shortened extended Hamming code. Consecutive pairs
  have XOR 1, so flipping the first pair selects the required coset for the
  opposite layer. After scaling by 2, duplicate the irrational coordinate's
  coefficient of sqrt(2) to preserve the Gram matrix and the dimension.
