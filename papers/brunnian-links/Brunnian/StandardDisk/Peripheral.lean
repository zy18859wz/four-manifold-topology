module

public import Brunnian.StandardDisk.NormalTransfer

/-!
# Peripheral comparison for disk complements

Use the inclusion into a capped sphere complement to compare all normal
circle systems in the disk complement. The inclusion of a smaller
exterior may carry its own basing.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function
open Appendix (E LocalGenerator)
open StandardSphere (pad)

variable {m : ℕ} {L : Link m} {D : LinkData (Fin m)} {N Z : Four}
    {a : V → V} {φ : FreeGroup (Fin m) ≃* D.O.π}

/-- The sphere meridian condition, the disk meridian condition, and the
normal circle test in any one tube system are equivalent. -/
theorem peripheral_iff
    (ha : IsDiff a (disk 4) Relative.plus)
    (e : Relative.displayed a L.coordinates = Relative.upper D)
    (t : ∃ u, Tubes L u)
    (hn : N.pts = Relative.plus \ ⋃ i, Relative.upper D i)
    (p : Regular L.punctured) (hb : IsDiff a (pad 4 '' L.punctured) N.pts)
    (k : Emb N D.O) (hk : k.f = id) (bk : Bijective k.π)
    (s : Emb Z N) (hs : s.f = id) (j : Emb Z D.O) (hj : j.f = id)
    (basis : MeridianBasis D.O D.u φ)
    {x : L.punctured} (c : (p.model hb).Basing x) (i : Fin m) (y : Z.π) :
    (Meridian D.O (D.u i) (j.π y) ↔
      L.Meridian x i ((p.model hb).basedLoops c (s.π y))) ∧
    ∀ u (h : Tubes L u) (r : Radius) (z : B 2),
      L.Meridian x i ((p.model hb).basedLoops c (s.π y)) ↔
        LocalGenerator (h.normalCircle i r z) x ((p.model hb).basedLoops c (s.π y)) := by
  have h (u) (hu : Tubes L u) (r : Radius) (z : B 2) :
      Meridian D.O (D.u i) (j.π y) ↔
        LocalGenerator (hu.normalCircle i r z) x ((p.model hb).basedLoops c (s.π y)) := by
    obtain ⟨v,tv,hv⟩ := hu.in_chart ha
    rw [e] at hv
    exact (hv.inclusion_iff basis hn k hk bk s hs j hj i y).trans
      (tv.represents_iff hu p hb c i r z (s.π y))
  have b : Meridian D.O (D.u i) (j.π y) ↔
      L.Meridian x i ((p.model hb).basedLoops c (s.π y)) := by
    constructor
    · intro hy
      obtain ⟨u,hu⟩ := t
      let r : Radius := ⟨1,zero_lt_one,le_rfl⟩
      let z : B 2 := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
      exact ⟨u,hu,r,z,(h u hu r z).mp hy⟩
    · rintro ⟨u,hu,r,z,hz⟩
      exact (h u hu r z).mpr hz
  exact ⟨b,fun u hu r z => b.symm.trans (h u hu r z)⟩

end Brunnian.StandardDisk
