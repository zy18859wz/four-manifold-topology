import EmbeddedSurfaces.Geometry.RimMeridian
import EmbeddedSurfaces.Topology.FourEdgeCircle
import EmbeddedSurfaces.Surface.LabelRecovery
import Mathlib.Topology.Subpath

/-! The complementary closed interval in an embedded, positively parametrized
circle. Its traversal passes through the parameter seam, with endpoints retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open Labels
variable {X : Type} [TopologicalSpace X] (f : C(Circle,X))
abbrev traversal := Cutoff.turn.map f.continuous
private def firstArc (a : I) : Path (f 1) (traversal f a) :=
  ((traversal f).subpath 0 a).cast (traversal f).source.symm rfl
private def lastArc (b : I) : Path (traversal f b) (f 1) :=
  ((traversal f).subpath b 1).cast rfl (traversal f).target.symm

def outer (a b : I) : Path (traversal f b) (traversal f a) := (lastArc f b).trans (firstArc f a)

private theorem times (hf : Injective f) {s t : I} (eqn : traversal f s=traversal f t) :
    s=t ∨ (s=0 ∧ t=1) ∨ (s=1 ∧ t=0) := by
  obtain ⟨n,hn⟩:=Circle.exp_eq_exp.mp (hf eqn)
  have off : s.val=t.val+n := by
    apply mul_left_cancel₀ (ne_of_gt Real.two_pi_pos)
    calc 2*Real.pi*s.val=2*Real.pi*t.val+n*(2*Real.pi) := hn
         _ = 2*Real.pi*(t.val+n) := by ring
  have lo : (-1:ℝ)≤n := by linarith [s.property.1,t.property.2]
  have hi : (n:ℝ)≤1 := by linarith [s.property.2,t.property.1]
  have low : (-1:ℤ)≤n := by exact_mod_cast lo
  have high : n≤1 := by exact_mod_cast hi
  interval_cases n
  · norm_num at off
    right; left; exact ⟨Subtype.ext (show s.val=0 by linarith [s.property.1,t.property.2]),
      Subtype.ext (show t.val=1 by linarith [s.property.1,t.property.2])⟩
  · left; exact Subtype.ext (by simpa using off)
  · norm_num at off
    right; right; exact ⟨Subtype.ext (show s.val=1 by linarith [s.property.2,t.property.1]),
      Subtype.ext (show t.val=0 by linarith [s.property.2,t.property.1])⟩

private theorem comb_injective {a b : I} (lt : a<b) : Injective (Icc.convexComb a b) := by
  intro s t e
  have scalar:=congrArg Subtype.val e
  change (1-s.val)*a.val+s.val*b.val=(1-t.val)*a.val+t.val*b.val at scalar
  apply Subtype.ext
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (b.val-a.val)*(s.val-t.val)=0 by nlinarith [scalar])).resolve_left (sub_ne_zero.mpr (show a.val<b.val from lt).ne'))

private theorem within {a b : I} (le : a≤b) (t : I) : Icc.convexComb a b t∈Icc a b := by
  have h := mem_range_self (f:=Icc.convexComb a b) t
  simpa [Path.range_subpathAux,uIcc_of_le le] using h

private theorem inj_outer (hf : Injective f) {a b : I} (ha : 0<a) (hab : a<b) (hb : b<1) :
    Injective (outer f a b) := by
  apply FourEdgeCircle.join
  · intro s t h
    let u := Icc.convexComb b 1
    have pos (v : I) : 0<u v := (ha.trans hab).trans_le (within b.property.2 v).1
    rcases times f hf (s:=u s) (t:=u t) h with eqn | ⟨hs,_⟩ | ⟨_,ht⟩
    · exact comb_injective hb eqn
    · exact ((pos s).ne' hs).elim
    · exact ((pos t).ne' ht).elim
  · intro s t h
    let u := Icc.convexComb 0 a
    have less (v : I) : u v<1 := (within a.property.1 v).2.trans_lt (hab.trans hb)
    rcases times f hf (s:=u s) (t:=u t) h with eqn | ⟨_,ht⟩ | ⟨hs,_⟩
    · exact comb_injective ha eqn
    · exact ((less t).ne ht).elim
    · exact ((less s).ne hs).elim
  · intro s t h
    let u := Icc.convexComb b 1
    let v := Icc.convexComb 0 a
    have lo : b≤u s := (within b.property.2 s).1
    have hi : v t≤a := (within a.property.1 t).2
    rcases times f hf (s:=u s) (t:=v t) h with eqn | ⟨hs,_⟩ | ⟨hs,ht⟩
    · exact (hab.not_ge ((show b≤v t from eqn ▸ lo).trans hi)).elim
    · exact (((ha.trans hab).trans_le lo).ne' hs).elim
    · exact ⟨comb_injective hb (hs.trans (Icc.convexComb_one b 1).symm),
        comb_injective ha (ht.trans (Icc.convexComb_zero 0 a).symm)⟩

theorem outer_embedded (hf : IsEmbedding f) {a b : I} (ha : 0<a) (hab : a<b) (hb : b<1) :
    IsEmbedding (outer f a b) := by
  have bas := ((outer (ContinuousMap.id Circle) a b).continuous.isClosedEmbedding
    (inj_outer _ Function.injective_id ha hab hb)).isEmbedding
  have eqn : (outer f a b : I→X)=f ∘ outer (ContinuousMap.id Circle) a b := by
    funext t
    simp only [Function.comp_apply,outer,Path.trans_apply]
    split <;> rfl
  rw [eqn]; exact hf.comp bas

theorem outer_image (a b t : I) :
    ∃ s∈Icc b 1 ∪ Icc 0 a, traversal f s=outer f a b t := by
  have h : outer f a b t ∈ range (outer f a b) := mem_range_self _
  rw [outer,Path.trans_range] at h
  rcases h with h|h
  · change _ ∈ range ((traversal f).subpath b 1) at h
    rw [Path.range_subpath_of_le _ _ _ b.property.2] at h
    obtain ⟨s,hs,eqn⟩:=h
    exact ⟨s,Or.inl hs,eqn⟩
  · change _ ∈ range ((traversal f).subpath 0 a) at h
    rw [Path.range_subpath_of_le _ _ _ a.property.1] at h
    obtain ⟨s,hs,eqn⟩:=h
    exact ⟨s,Or.inr hs,eqn⟩

theorem outer_word (a b : I) :
    freeClass (.mk (traversal f))=freeClass (.mk (((traversal f).subpath a b).trans (outer f a b))) := by
  let γ := traversal f
  let P : Arrow _ _ := .mk (firstArc f a)
  let Q : Arrow _ _ := .mk (γ.subpath a b)
  let L : Arrow _ _ := .mk (lastArc f b)
  have H := ((Path.Homotopic.subpath_trans_subpath γ 0 a b).hcomp (Path.Homotopic.refl (γ.subpath b 1))).trans
    (Path.Homotopic.subpath_trans_subpath γ 0 b 1)
  have Hd := H.pathCast γ.source.symm γ.target.symm
  rw [Path.subpath_zero_one] at Hd
  have eqn : (P ▷ Q) ▷ L=.mk γ := _root_.Quotient.sound Hd
  change freeClass (.mk γ)=freeClass (Q ▷ L ▷ P)
  rw [←eqn]
  have h := freeClass_whisker P (Q ▷ L ▷ P)
  simpa [Path.Homotopic.Quotient.trans_assoc] using h

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.outer_embedded
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.outer_image
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.outer_word
