module

public import Formal.Bounds
public import Formal.VisualDescent

@[expose] public section
noncomputable section
namespace Niu

section Descent
variable {P Q R : Type} [Group P] [Group Q] [Group R] (q : P →* Q)
  (hq : Function.Surjective q) (f : P →* R)
  (h : ∀ a b, q a = q b → f a = f b)

def factorHom : Q →* R := MonoidHom.mk' (fun a => f (hq a).choose) (by
  intro a b
  rw [← map_mul]
  apply h
  rw [(hq _).choose_spec, map_mul, (hq _).choose_spec, (hq _).choose_spec])

@[simp] theorem factorHom_apply (a : P) : factorHom q hq f h (q a) = f a :=
  h _ _ (hq _).choose_spec

end Descent

/-- Isotopic levels yield the same relative class also at intermediate times. -/
theorem class_level {M : Type} [TopologicalSpace M] (o : Orientation M)
    (p : unitInterval → Pos o) (hp : (topPaths o).regular p) (t : unitInterval) :
    qTop o (p 0) = qTop o (p t) := by
  apply (topPaths o).eq_iff.mpr
  refine ⟨fun s => p (s*t), by simp, by simp, ?_⟩
  have hc : Continuous (fun z : unitInterval × M => (z.1 * t,z.2)) := by fun_prop
  exact ⟨hp.1.comp hc, hp.2.comp hc⟩

namespace Deck
variable {G M X Z : Type} [Group G] [TopologicalSpace M] [MetricSpace X] [MetricSpace Z]
    (d : Deck G M X) (o : Orientation M) (I : Interpolation d.ρ)

def toPos : ↥d.outer.ker →* Pos o :=
  d.outer.ker.subtype.codRestrict (positive o) (fun f =>
    positive_of_homotopy o ((d.homotopy_iff I _).mp f.property))

def classT : ↥d.outer.ker →* T o d.act :=
  ((qTop o).comp (d.toPos o I)).codRestrict (topAction o d.act).ker (fun f => f.property)

theorem classT_onto : Function.Surjective (d.classT o I) := by
  rintro ⟨b,hb⟩
  obtain ⟨f,rfl⟩ := (topPaths o).onto b
  exact ⟨⟨f.val,hb⟩,rfl⟩

theorem classT_eq {a b : ↥d.outer.ker} (he : d.classT o I a = d.classT o I b) :
    ∃ p : unitInterval → ↥d.outer.ker, p 0 = a ∧ p 1 = b ∧
      Continuous (fun z : unitInterval × M => (p z.1).val z.2) ∧
      Continuous (fun z : unitInterval × M => (p z.1).val.symm z.2) := by
  have eq : qTop o (d.toPos o I a) = qTop o (d.toPos o I b) := congrArg Subtype.val he
  obtain ⟨q, h₀, h₁, hq⟩ := (topPaths o).eq_iff.mp eq
  have hh (t : unitInterval) : (q t).val ∈ d.outer.ker := by
    change topAction o d.act (qTop o (q t)) = 1
    rw [← class_level o q hq t, h₀]
    exact a.property
  exact ⟨fun t => ⟨(q t).val,hh t⟩,
    Subtype.ext (congrArg (fun x : Pos o => x.val) h₀),Subtype.ext (congrArg (fun x : Pos o => x.val) h₁),hq⟩

variable (hz : Subgroup.center G = ⊥) (hi : ∀ a, Isometry (d.ρ a))
    (hk : CocompactDeck d.ρ) {v : Visual X Z} {g : G} (R : Radial v (d.ρ g))

include hz hi hk in
theorem canonical_bound (f : ↥d.outer.ker) :
    ∃ D, ∀ x, dist x (d.canonical hz f x) ≤ D :=
  d.bounded hi hk (d.canonical_central hz f)

def readLift : ↥d.outer.ker →* ↥Rel :=
  MonoidHom.mk' (fun f => R.descend (d.canonical hz f)
    (d.canonical_central hz f g) (d.canonical_bound hz hi hk f)) (by
      intro a b
      simp only [map_mul]
      apply R.descend_mul)

include hi hk hz in
theorem readLift_eq (a b : ↥d.outer.ker) (he : d.classT o I a = d.classT o I b) :
    qB (d.readLift hz hi hk R a) = qB (d.readLift hz hi hk R b) := by
  obtain ⟨p, h₀, h₁, hc, hj⟩ := d.classT_eq o I he
  let F : unitInterval → X ≃ₜ X := fun t => d.canonical hz (p t)
  have c : Continuous (fun z : unitInterval × X => F z.1 z.2) := d.canonical_joint hz p hc
  have j : Continuous (fun z : unitInterval × X => (F z.1).symm z.2) := by
    have h := d.canonical_joint hz (fun t => (p t)⁻¹) hj
    simpa only [F,map_inv,Homeomorph.inv_apply] using h
  have k : ∀ t, d.Central (F t) := fun t => d.canonical_central hz _
  obtain ⟨D,hD⟩ := d.uniform hi hk F k c
  apply qB_eq_iff.mpr
  exact ⟨fun t => d.readLift hz hi hk R (p t), by simp only [h₀], by simp only [h₁],
    R.descend_joint F (fun t => k t g) D hD c j⟩

/-- The cyclic-cover detector, defined before introducing any local words. -/
def L : T o d.act →* B := factorHom (d.classT o I) (d.classT_onto o I)
  (qB.comp (d.readLift hz hi hk R)) (d.readLift_eq o I hz hi hk R)

theorem L_apply (f : ↥d.outer.ker) :
    d.L o I hz hi hk R (d.classT o I f) =
      qB (R.descend (d.canonical hz f) (d.canonical_central hz f g)
        (d.canonical_bound hz hi hk f)) :=
  factorHom_apply _ _ _ _ _

end Deck
end Niu
