/- SPDX-License-Identifier: MIT -/
import CompositeParityMatchingEPG

namespace CompositeThreePrimeDefault21
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral OddEPG CompositeParityMatchingEPG

set_option maxHeartbeats 30000000
set_option maxRecDepth 50000

def d (b : Bool) (i : Fin 5) : ZMod 21 :=
  if b then (![4,6,10,2,8] : Fin 5 → ZMod 21) i
  else (![3,5,9,1,7] : Fin 5 → ZMod 21) i

def f : Fin 10 → ZMod 21 := ![0,18,1,17,2,14,3,4,6,13]

def L (b : Bool) (i : Fin 5) : List (ZMod 21) :=
  if b then (![[0, 4, 8, 12, 16, 20, 3, 7, 11, 15, 19, 2, 6, 10, 14, 18, 1, 5, 9, 13, 17],
    [0, 6, 12, 14, 8, 10, 16, 18, 3, 1, 20, 5, 11, 17, 2, 4, 19, 13, 7, 9, 15],
    [0, 10, 20, 9, 19, 8, 18, 7, 17, 6, 16, 5, 15, 4, 14, 3, 13, 2, 12, 1, 11],
    [0, 2, 8, 6, 4, 10, 12, 18, 20, 14, 16, 1, 7, 5, 3, 9, 11, 13, 15, 17, 19],
    [0, 8, 16, 3, 11, 19, 6, 14, 1, 9, 17, 4, 12, 20, 7, 15, 2, 10, 18, 5, 13]] : Fin 5 → List (ZMod 21)) i
  else (![[0, 7, 10, 13, 20, 6, 3, 17, 14, 11, 4, 1, 8, 5, 2, 9, 16, 19, 12, 15, 18],
    [0, 5, 10, 1, 17, 12, 7, 16, 11, 2, 18, 6, 15, 20, 4, 13, 8, 3, 19, 14, 9],
    [0, 12, 3, 15, 10, 19, 7, 2, 14, 5, 17, 8, 20, 11, 6, 1, 13, 18, 9, 4, 16],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20],
    [0, 3, 10, 17, 20, 2, 16, 13, 6, 9, 12, 5, 19, 1, 15, 8, 11, 18, 4, 7, 14]] : Fin 5 → List (ZMod 21)) i

def c (b : Bool) (i : Fin 5) (z : ZMod 21) : ZMod 21 := (L b i)[z.val]!

theorem default21_factorization :
    HasFactors (extendedPetersen (oddFoldedLengths 5)) 11 := by
  exact composite_cyclicHamilton_factors 5 (by decide) (oddFoldedLengths 5) (by decide) d f
    (by decide) c (by decide) (by decide) (by decide) (by decide)

theorem default21_chromaticIndex :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths 5)) 11 := by
  classical
  exact hasFactors_chromaticIndex _ default21_factorization

#print axioms default21_factorization
#print axioms default21_chromaticIndex
end CompositeThreePrimeDefault21
