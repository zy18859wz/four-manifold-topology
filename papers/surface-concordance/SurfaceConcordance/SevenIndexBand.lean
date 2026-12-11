import SurfaceConcordance.SevenIndexRetract
noncomputable section
namespace SurfaceConcordance.DiskBundle
open Set Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {π : C(E,B)}

namespace Double
variable (D : Double π)

open Band (half half_add_half)
def diameter (r t : I) : Disk :=
  ⟨(((1 - 2 * t.val) * r.val : ℝ) : ℂ), by
    rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have h : |1 - 2 * t.val| ≤ 1 := abs_le.mpr (by constructor <;> linarith [t.property.1,t.property.2])
    rw [abs_of_nonneg r.property.1]
    exact (mul_le_of_le_one_left r.property.1 h).trans r.property.2⟩

theorem diameter_flip (r t : I) : diameter r (Klein.reflect.d t) = reflect (diameter r t) := by
  apply Subtype.ext
  change (((1-2*(1-t.val))*r.val : ℝ) : ℂ) = -conj (((1-2*t.val)*r.val : ℝ) : ℂ)
  rw [Complex.conj_ofReal,← Complex.ofReal_neg]
  congr 1
  ring

theorem diameter_zero (r : I) : diameter r 0 = pos r := Subtype.ext (by simp [diameter,pos])

theorem diameter_injective {r : I} (hr : 0 < r.val) : Function.Injective (diameter r) := by
  intro t u eq
  have h := congrArg (fun z : Disk => z.val.re) eq
  simp only [diameter,Complex.ofReal_re] at h
  have := mul_right_cancel₀ hr.ne' h
  exact Subtype.ext (by linarith)

variable (c : C(UnitAddCircle,E)) (odd : ∀ u,c (u + half) = D.deck (c u))

/-- The restriction of the real diameter to a lifted one-sided circle. -/
def mobius (odd : ∀ u,c (u + half) = D.deck (c u)) (r : I) : C(Klein.Mobius,D.Total) :=
  Klein.reflect.descend ⟨fun z => D.q (c z.2,diameter r z.1),
    D.continuous_q.comp ((c.continuous.comp continuous_snd).prodMk (by unfold diameter; fun_prop))⟩
    (by
      intro z
      change D.q (c (z.2+half),diameter r (Klein.reflect.d z.1)) = D.q (c z.2,diameter r z.1)
      rw [odd,diameter_flip]
      exact D.q_turn (c z.2,diameter r z.1))

theorem mobius_rim (r : I) (u : UnitAddCircle) :
    D.mobius c odd r (Klein.rim u) = D.lift r (c u) :=
  congrArg (fun z => D.q (c u,z)) (diameter_zero r)

theorem mobius_closed [T2Space E] (inj : Function.Injective c) (r : I) (hr : 0 < r.val) :
    IsClosedEmbedding (D.mobius c odd r) := by
  apply (D.mobius c odd r).continuous.isClosedEmbedding
  intro p q e
  obtain ⟨⟨t,u⟩,rfl⟩ := Klein.reflect.surj p
  obtain ⟨⟨s,v⟩,rfl⟩ := Klein.reflect.surj q
  apply (Klein.reflect.eq _ _).mpr
  rcases (D.eq (c u,diameter r t) (c v,diameter r s)).mp e with h|h
  · exact .inl (Prod.ext (diameter_injective hr (congrArg Prod.snd h)) (inj (congrArg Prod.fst h)))
  · exact .inr (Prod.ext (diameter_injective hr
      ((congrArg Prod.snd h).trans (diameter_flip r t).symm))
        (inj ((congrArg Prod.fst h).trans (odd u).symm)))

theorem mobius_meets (r : I) (hr : 0 < r.val) (z : Klein.Mobius) :
    D.mobius c odd r z ∈ range (D.lift r) ↔ z ∈ range Klein.rim := by
  constructor
  · rintro ⟨x,ex⟩
    obtain ⟨⟨t,u⟩,rfl⟩ := Klein.reflect.surj z
    rcases (D.eq (x,pos r) (c u,diameter r t)).mp ex with h|h
    · have ht : t = 0 := diameter_injective hr ((congrArg Prod.snd h).trans (diameter_zero r).symm)
      exact ⟨u,ht.symm ▸ rfl⟩
    · have e : diameter r t = reflect (pos r) := congrArg Prod.snd h
      rw [← diameter_zero,← diameter_flip] at e
      have ht := diameter_injective hr e
      exact ⟨u+half,(Klein.reflect.eq _ _).mpr (.inr (Prod.ext ht (by
        change u = u+half+half
        rw [add_assoc,half_add_half,add_zero])))⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_,(D.mobius_rim c odd r u).symm⟩

end Double
end SurfaceConcordance.DiskBundle
