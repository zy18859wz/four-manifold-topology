module

public import Brunnian.Background.CircleMap

/-!
# Whiskers and free homotopy

Conjugation is realized by moving the base point along the whisker. The
middle step of the proof uses ordinary path homotopy relative to endpoints.
-/

@[expose] public section
noncomputable section
namespace Brunnian.CircleMap
open Function Set Topology unitInterval CategoryTheory

variable {Y : Type} [TopologicalSpace Y] {x y z : Y}

theorem ofLoop_congr {p : Path x x} {q : Path y y} (e : ∀ t, p t = q t) :
    ofLoop p = ofLoop q := by
  apply ContinuousMap.ext
  intro u
  obtain ⟨t,rfl⟩ := tour_surj u
  rw [ofLoop_apply,ofLoop_apply,e]

theorem ofLoop_homotopic {p q : Path x x} (h : p.Homotopic q) :
    (ofLoop p).Homotopic (ofLoop q) := by
  obtain ⟨H⟩ := h
  let a (t : I) : Path x x :=
    ⟨⟨fun s => H (t,s),by fun_prop⟩,H.source t,H.target t⟩
  have e₀ : a 0 = p := Path.ext (funext H.apply_zero)
  have e₁ : a 1 = q := Path.ext (funext H.apply_one)
  rw [← e₀,← e₁]
  exact family a H.continuous

def initial (h : Path x y) (u : I) : Path x (h u) where
  toFun t := h (u * t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

def whisker (p : Path x x) (h : Path x y) : Path y y :=
  h.symm.trans (p.trans h)

theorem ofLoop_whisker (p : Path x x) (h : Path x y) :
    (ofLoop p).Homotopic (ofLoop (whisker p h)) := by
  have a : Continuous ↿(initial h) := by
    change Continuous (fun z : I × I => h (z.1 * z.2))
    fun_prop
  have b : Continuous ↿(fun _ : I => p) := p.continuous.comp continuous_snd
  have h₀ : (ofLoop p).Homotopic (ofLoop (whisker p (Path.refl x))) :=
    (ofLoop_homotopic ((Path.Homotopic.refl_trans (p.trans (Path.refl x))).trans
      (Path.Homotopic.trans_refl p))).symm
  have h₁ := family (fun t => whisker p (initial h t))
    (Path.trans_continuous_family _ (Path.symm_continuous_family _ a) _
      (Path.trans_continuous_family _ b _ a))
  have e₀ : ofLoop (whisker p (initial h 0)) = ofLoop (whisker p (Path.refl x)) := by
    apply ofLoop_congr
    intro t
    simp only [whisker,Path.trans_apply]
    split_ifs <;> simp [initial]
  have e₁ : ofLoop (whisker p (initial h 1)) = ofLoop (whisker p h) := by
    apply ofLoop_congr
    intro t
    simp only [whisker,Path.trans_apply]
    split_ifs <;> simp [initial]
  rw [e₀,e₁] at h₁
  exact h₀.trans h₁

def element (p : Path x x) := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)

theorem ofLoop_of_conj (p : Path x x) (q : Path y y)
    (a : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk z)
    (b : FundamentalGroupoid.mk y ≅ FundamentalGroupoid.mk z)
    (e : a.conj (element p) = b.conj (element q)) : (ofLoop p).Homotopic (ofLoop q) := by
  obtain ⟨u,hu⟩ := Path.Homotopic.Quotient.mk_surjective
    (show Path.Homotopic.Quotient x z from a.hom)
  obtain ⟨v,hv⟩ := Path.Homotopic.Quotient.mk_surjective
    (show Path.Homotopic.Quotient y z from b.hom)
  have eq (s : Y) (r : Path s s) (d : FundamentalGroupoid.mk s ≅ FundamentalGroupoid.mk z)
      (w : Path s z) (hw : Path.Homotopic.Quotient.mk w = d.hom) :
      element (whisker r w) = d.conj (element r) := by
    have e' : (Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk w :
        FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk z) = d := Iso.ext hw
    rw [← e']
    rfl
  have he := (eq _ p a u hu).trans (e.trans (eq _ q b v hv).symm)
  have hc : (whisker p u).Homotopic (whisker q v) :=
    Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath he)
  exact (ofLoop_whisker p u).trans ((ofLoop_homotopic hc).trans (ofLoop_whisker q v).symm)

end Brunnian.CircleMap
