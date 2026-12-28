# agda-fermions

Finite systems of fermions in Agda with `--safe --without-K`: occupation states, signed creation and
annihilation operators, Wick's theorem, and bounds for the number of states of bounded energy.

A state of n modes says which modes are occupied, so it is a subset of n points, and the states with k
occupied modes number the basis of the k-th exterior power. Creating a particle that is already there gives
zero, and exchanging two operators changes the sign. All results are finite: energies are natural numbers and
the coefficients lie in a commutative ring, often ℤ.

The [theorem index](docs/THEOREM-INDEX.md) lists results and assumptions.

| Topic | Start with |
|---|---|
| States with k of n modes occupied | [`Arithmetic.FermionBasis`](src/Arithmetic/FermionBasis.agda) |
| Creation and annihilation, anticommutation relations | [`Arithmetic.FermionOperators`](src/Arithmetic/FermionOperators.agda) |
| Wick's theorem over an algebra | [`Algebra.Wick`](src/Algebra/Wick.agda) |
| A complete contraction is a determinant | [`Algebra.WickFullContraction`](src/Algebra/WickFullContraction.agda) |
| Energy of a state | [`Arithmetic.FermionEnergy`](src/Arithmetic/FermionEnergy.agda) |
| The inverse of the pairing on states of bounded energy | [`Arithmetic.FermionPascal`](src/Arithmetic/FermionPascal.agda) |
| Upper and lower bounds for the number of states | [`Arithmetic.FermionAsymptoticUpper`](src/Arithmetic/FermionAsymptoticUpper.agda), [`Arithmetic.FermionLowerCount`](src/Arithmetic/FermionLowerCount.agda) |
| Two crossing wires and their factorizations | [`Arithmetic.Crossing`](src/Arithmetic/Crossing.agda), [`Arithmetic.FermionCrossing`](src/Arithmetic/FermionCrossing.agda) |

Many modules are constructive counterparts of the Lean development for *Euclidean geometry in the asymptotic
spectrum of tensors* ([openai/math, `SpectralBooks/Fermion`](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion)).
Each module names its source and the differences.

## Dependencies

The Agda standard library 2.4.1,
[agda-number-theory](https://github.com/verify-right/agda-number-theory),
[agda-polynomial-algebra](https://github.com/verify-right/agda-polynomial-algebra),
[agda-probability](https://github.com/verify-right/agda-probability),
[agda-linear-algebra](https://github.com/verify-right/agda-linear-algebra) and
[agda-module-theory](https://github.com/verify-right/agda-module-theory).
[agda-tensor-geometry](https://github.com/verify-right/agda-tensor-geometry) uses this library for ranks and prices of crossings.

    agda --safe --without-K src/Fermions.agda

## Origins

Lean code, papers and textbooks behind each module are in the Origin column of the [theorem index](docs/THEOREM-INDEX.md).
