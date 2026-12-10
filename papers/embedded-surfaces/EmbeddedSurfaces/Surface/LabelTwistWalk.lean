import EmbeddedSurfaces.Surface.LabelCompletion
import Mathlib.GroupTheory.Subgroup.Center

/-! Ordering a set of Dehn twist generators by successive intersection one.
A twist about the last curve fixes the old stabilizer under conjugation.
It can move the next curve outside the finite prefix. -/
noncomputable section
open Set Function
namespace EmbeddedSurfaces.Geometry.Labels
variable {S : ClosedOriented 2}

private theorem meetIn_move (f : positive S) {c d : CurveClass S} {n : ℕ}
    (h : MeetIn S c d n) :
    MeetIn S ((QuotientGroup.mk f : MappingClass S) • c) ((QuotientGroup.mk f : MappingClass S) • d) n := by
  obtain ⟨a,b,rfl,rfl,fin,card⟩ := h
  refine ⟨move S f a,move S f b,rfl,rfl,?_,?_⟩
  · change (f.val '' a.val ∩ f.val '' b.val).Finite
    rw [←image_inter f.val.injective]
    exact fin.image _
  · change (f.val '' a.val ∩ f.val '' b.val).ncard=n
    rw [←image_inter f.val.injective,Set.ncard_image_of_injective _ f.val.injective,card]

theorem meetOnce_action (f : MappingClass S) {a b : CurveClass S} (h : MeetOnce S a b) :
    MeetOnce S (f • a) (f • b) := by
  obtain ⟨p,rfl⟩ := QuotientGroup.mk_surjective f
  refine ⟨meetIn_move p h.1,fun hz => h.2 ?_⟩
  simpa only [QuotientGroup.mk_inv,inv_smul_smul] using meetIn_move p⁻¹ hz

theorem nonseparating_action (f : MappingClass S) {c : CurveClass S} (h : Nonseparating S c) :
    Nonseparating S (f • c) := by
  obtain ⟨p,rfl⟩ := QuotientGroup.mk_surjective f
  obtain ⟨a,rfl,conn⟩ := h
  refine ⟨move S p a,rfl,?_⟩
  change IsConnected (p.val '' a.val)ᶜ
  rw [←p.val.image_compl]
  exact conn.image _ p.val.continuous.continuousOn

/-- Independent mapping-class facts used in the ordering argument.
The twist fixes its curve, is natural under positive mapping classes, and
its nonnegative iterates on a geometric dual are distinct. -/
structure TwistAction (S : ClosedOriented 2) where
  twist : CurveClass S → MappingClass S
  fixes (c) : twist c • c = c
  natural (f : MappingClass S) (c) : twist (f • c) = f * twist c * f⁻¹
  dualOrbit {c d} : MeetOnce S c d → Injective (fun n : ℕ => twist c ^ n • d)

namespace TwistAction
variable (T : TwistAction S)

private theorem commutes {f : MappingClass S} {c : CurveClass S} (h : f • c = c) :
    Commute f (T.twist c) := by
  have q := T.natural f c
  rw [h] at q
  exact ((eq_mul_inv_iff_mul_eq.mp q).symm : _)

private theorem escape (P : List (CurveClass S)) {c d} (h : MeetOnce S c d) :
    ∃ n : ℕ, T.twist c ^ n • d ∉ P := by
  classical
  by_contra! allIn
  exact (infinite_range_of_injective (T.dualOrbit h)) (P.finite_toSet.subset (by
    rintro _ ⟨n,rfl⟩
    exact allIn n))

/-- Extend a fresh prefix along any finite walk. Each remaining segment
can be twisted about its first vertex. The new pointwise stabilizer is
contained in the old one, including on curves changed by later twists. -/
theorem freshen (T : TwistAction S) (P : List (CurveClass S)) (c : CurveClass S) (tail : List (CurveClass S))
    (fresh : (P++[c]).Nodup) (walk : (c::tail).IsChain (MeetOnce S))
    (ns : ∀ v∈tail, Nonseparating S v) :
    ∃ out : List (CurveClass S), (P++[c]++out).Nodup ∧
      (c::out).IsChain (MeetOnce S) ∧ (∀ v∈out, Nonseparating S v) ∧
      stabilizer S (P++[c]++out) ≤ stabilizer S (P++[c]++tail) := by
  classical
  cases tail with
  | nil => exact ⟨[],by simpa,by simp,by simp,le_rfl⟩
  | cons d rest =>
    have edge : MeetOnce S c d := (List.isChain_cons_cons.mp walk).1
    have restChain := (List.isChain_cons_cons.mp walk).2
    obtain ⟨n,hn⟩ := T.escape (P++[c]) edge
    let t := T.twist c ^ n
    have fixc : t • c=c := by
      change T.twist c ^ n • c=c
      clear hn
      induction n with
      | zero => simp
      | succ n ih => simpa only [pow_succ,mul_smul,T.fixes] using ih
    have hnew : ((P++[c])++[t • d]).Nodup :=
      List.nodup_append'.mpr ⟨fresh,by simp,by simpa using hn⟩
    have nextWalk : (t • d :: rest.map (fun x => t • x)).IsChain (MeetOnce S) :=
      List.isChain_map_of_isChain (fun x => t • x) (fun a b e => meetOnce_action t e) restChain
    obtain ⟨out,hout,hw,hns,hsub⟩ := freshen T (P++[c]) (t • d) (rest.map (fun x => t • x)) hnew nextWalk (by
      intro x hx; obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx
      exact nonseparating_action t (ns _ (List.mem_cons_of_mem _ hv)))
    refine ⟨(t • d)::out,by simpa [List.append_assoc] using hout,
      List.isChain_cons_cons.mpr ⟨by simpa only [fixc] using meetOnce_action t edge,hw⟩,?_,?_⟩
    · intro v hv; rcases List.mem_cons.mp hv with rfl|hr
      · exact nonseparating_action t (ns _ List.mem_cons_self)
      · exact hns _ hr
    · intro f hf
      have after := hsub (by simpa [List.append_assoc] using hf)
      have keep : ∀ v∈P++[c], f • v=v := fun v hv => after v (List.mem_append_left _ (List.mem_append_left _ hv))
      have commute : Commute f t := (T.commutes (keep c (by simp))).pow_right n
      intro v hv
      rcases List.mem_append.mp hv with old|tail
      · exact keep v old
      · have tfixed : f • (t • v)=t • v := by
          rcases List.mem_cons.mp tail with rfl|hr
          · exact after _ (by simp)
          · exact after _ (List.mem_append_right _ (List.mem_map_of_mem hr))
        apply (MulAction.injective t)
        calc
          t • (f • v) = f • (t • v) := by rw [←mul_smul,←mul_smul,commute.eq]
          _ = t • v := tfixed
termination_by tail.length
decreasing_by simp_all

end TwistAction
end EmbeddedSurfaces.Geometry.Labels

#print axioms EmbeddedSurfaces.Geometry.Labels.TwistAction.freshen
