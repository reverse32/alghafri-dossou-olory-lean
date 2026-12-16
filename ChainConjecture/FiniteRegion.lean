/-
  ChainConjecture/FiniteRegion.lean

  Executable DP verifier and Lean 4 `native_decide` proof for the finite bounded region
  2 <= q <= 6, s >= 3, 4 * xs < 3 * m + 17 (m <= 48, xs <= 40)
  in Step 2c of Theorem 4.
-/
import ChainConjecture.Basic

namespace ChainConjecture

/-- Executable DP checker verifying Delta >= 1 for EVERY reachable state in
    2 <= q <= 6, s >= 3, 4 * xs < 3 * m + 17 (m <= 48, xs <= 40). -/
def checkFiniteRegion : Bool := Id.run do
  for xs in [2:41] do
    let xsI : Int := xs
    let mut opts : Array (Nat × Nat × Int) := #[]
    for mj in [1:15] do
      let lm := L (mj : Int)
      if lm > xsI then break
      let maxT := (xsI - lm).toNat
      for tj in [0:maxT + 1] do
        opts := opts.push (mj, tj, (tj : Int) + lm)
    let strideT := 235
    let size := 49 * strideT * 2
    let mut dpP : Array Int := Array.replicate size 0
    let mut dpS : Array Int := Array.replicate size 0
    dpP := dpP.set! 0 1
    let mut active : Array Nat := #[0]
    for qCur in [1:7] do
      let mut newP : Array Int := Array.replicate size 0
      let mut newS : Array Int := Array.replicate size 0
      let mut newAct : Array Nat := #[]
      for idx in active do
        let p0 := dpP[idx]!
        let s0 := dpS[idx]!
        let hasXs := idx % 2
        let mt := idx / 2
        let m0 := mt / strideT
        let t0 := mt % strideT
        for (mj, tj, yj) in opts do
          let nm := m0 + mj
          if nm > 48 then continue
          let nt := t0 + tj
          let nh := if hasXs == 1 || yj == xsI then 1 else 0
          let nidx := (nm * strideT + nt) * 2 + nh
          let np := p0 * yj
          let ns := s0 + (yj - 1)
          let curP := newP[nidx]!
          if curP == 0 then
            newP := newP.set! nidx np
            newS := newS.set! nidx ns
            newAct := newAct.push nidx
          else
            if np < curP then newP := newP.set! nidx np
            if ns < newS[nidx]! then newS := newS.set! nidx ns
      dpP := newP
      dpS := newS
      active := newAct
      if qCur ≥ 2 then
        for idx in active do
          if idx % 2 == 0 then continue
          let mt := idx / 2
          let m := mt / strideT
          let t := mt % strideT
          let mI : Int := m
          let tI : Int := t
          if !(4 * xsI < 3 * mI + 17) then continue
          let P := dpP[idx]!
          let S1 := dpS[idx]!
          for s in [3:qCur + 2] do
            let sI : Int := s
            let TI := (sI - 1) + tI
            for (mn, tn, yn) in opts do
              let mnI : Int := mn
              let tnI : Int := tn
              let ap := yn - 1
              let dL := L (mI + mnI + 1) - L (mI + 1)
              for ds in ([0, 1] : List Int) do
                let dT := tnI + ds
                let dLHS := (2 * xsI * P + binom2 (sI + ds + 1) - 1) * ap
                  + ds * (2 * (sI + 1) + (sI + 1) * (S1 + xsI - 1))
                let dRHS := (xsI + TI + 1) * dL + dT * (L (mI + mnI + 1) + xsI + TI) + binom2 dT
                if dLHS ≤ dRHS then
                  return false
  return true

/-- Lean 4 verification of the entire finite bounded region (13,879 reachable states). -/
theorem finite_region_verified : checkFiniteRegion = true := by
  native_decide

end ChainConjecture
