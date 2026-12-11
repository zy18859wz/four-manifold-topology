import SurfaceConcordance.ConcatTrack
import Mathlib.Topology.Homotopy.Path
noncomputable section
namespace SurfaceConcordance.Geometric
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f g : C(S,X)}
/-- A continuous homotopy through collared tracks, with the two embedding
maps fixed throughout. There is no common collar or smoothness hypothesis. -/
def RelEnds (A B : Track f g) : Prop := ∃ T : I → Track f g,
  (Continuous fun w : I × (S × I) => (T w.1).map w.2) ∧ T 0 = A ∧ T 1 = B
theorem RelEnds.refl (A : Track f g) : RelEnds A A :=
  ⟨fun _ => A,A.map.continuous.comp continuous_snd,rfl,rfl⟩
theorem RelEnds.symm {A B : Track f g} (h : RelEnds A B) : RelEnds B A := by
  obtain ⟨T,c,h₀,h₁⟩ := h
  exact ⟨fun r => T (unitInterval.symm r),
    c.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd),
    (by simpa using h₁),(by simpa using h₀)⟩
theorem RelEnds.trans {A B C : Track f g} (ab : RelEnds A B) (bc : RelEnds B C) : RelEnds A C := by
  obtain ⟨P,pc,p₀,p₁⟩ := ab
  obtain ⟨Q,qc,q₀,q₁⟩ := bc
  let V (r : I) := if r ≤ Concat.mid then P (Concat.unlow r) else Q (Concat.unhigh r)
  have lm : Concat.unlow Concat.mid = 1 := Concat.unlow_low 1
  have hm : Concat.unhigh Concat.mid = 0 := by rw [show Concat.mid = Concat.high 0 from Concat.join_eq,Concat.unhigh_high]
  have zero : Concat.unlow 0 = 0 := by
    have e : Concat.low 0 = 0 := by apply Subtype.ext; norm_num [Concat.low]
    simpa only [e] using Concat.unlow_low 0
  have one : Concat.unhigh 1 = 1 := by
    have e : Concat.high 1 = 1 := by apply Subtype.ext; norm_num [Concat.high]
    simpa only [e] using Concat.unhigh_high 1
  refine ⟨V,?_,?_,?_⟩
  · have cont := Continuous.if_le (pc.comp ((Concat.unlow_cont.comp continuous_fst).prodMk continuous_snd))
      (qc.comp ((Concat.unhigh_cont.comp continuous_fst).prodMk continuous_snd))
      continuous_fst continuous_const (fun w (h : w.1 = Concat.mid) => by
        simp only [Function.comp_apply,Prod.map_apply, h,lm,hm,p₁,q₀])
    apply cont.congr
    intro w
    dsimp [V]
    split <;> rfl
  · simpa [V,zero] using p₀
  · have h : ¬(1:I) ≤ Concat.mid := by change ¬(1:ℝ) ≤ 1/2; norm_num
    simpa [V,h,one] using q₁
end SurfaceConcordance.Geometric
