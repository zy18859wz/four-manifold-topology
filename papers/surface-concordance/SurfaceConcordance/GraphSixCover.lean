import SurfaceConcordance.GraphSixSeams

/-! The actual projection of the connected multisection is a covering,
including the two joining seams, with exactly d points in every fibre. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}

theorem chain_compact (d i : ℕ) : IsCompact (chain d i) := by
  have hp (k) : IsCompact (patch d k) :=
    (rest_compact.image (horizontal d k).continuous).union
      (isCompact_range (bridge d k).continuous)
  induction i with
  | zero => exact hp 0
  | succ i ih => exact ih.union (hp _)

instance sheets_compact (d) : CompactSpace ↥(sheets d) :=
  isCompact_iff_compactSpace.mp (chain_compact d (d-1))

def site (d : ℕ) : C(↥(sheets d),Surface) :=
  ⟨fun z => (folded d z).1,(folded d).continuous.fst⟩

theorem site_left {x : ↥(sheets d)} {s : Surface} {i : ℕ}
    (h : horizontal d i s = x.val) : site d x = s := by
  have e : folded d x = (s,clip (2*level d i)) := attach.inj_left
    ((folded_eq d x).trans (congrArg fold h.symm))
  exact congrArg (fun q : Q => q.1) e

theorem site_bridge {x : ↥(sheets d)} {a : Ann} {i : ℕ}
    (h : bridge d i a = x.val) : site d x = B a := by
  obtain ⟨t,ht⟩ := fold_climb a (realLift d i a.1)
  have e : folded d x = (B a,t) := attach.inj_left
    ((folded_eq d x).trans ((congrArg fold h.symm).trans ht))
  exact congrArg (fun q : Q => q.1) e

def localPiece (σ : Equiv.Perm (Fin d)) (i : Fin d) : Set ↥(sheets d) :=
  Subtype.val ⁻¹' (horizontal d (σ i) '' rest ∪ range (bridge d i))

variable {U : Set Surface} {σ : Equiv.Perm (Fin d)}

theorem Fits.horizontal_eq (hs : Fits d U σ) {i : Fin d} {x : ↥(sheets d)}
    (hx : site d x ∈ U) (hr : site d x ∈ rest) (hp : x ∈ localPiece σ i) :
    x.val = horizontal d (σ i) (site d x) := by
  rcases hp with ⟨s,_,he⟩|⟨a,he⟩
  · rw [site_left he,he]
  · have h := site_bridge he
    rw [h] at hx hr ⊢
    exact he.symm.trans (hs i a hr hx)

theorem bridge_form {i : Fin d} {x : ↥(sheets d)}
    (hr : site d x ∉ rest) (hp : x ∈ localPiece σ i) :
    ∃ a, bridge d i a = x.val := by
  rcases hp with ⟨s,hs,he⟩|ha
  · exact (hr ((site_left he).symm ▸ hs)).elim
  · exact ha

theorem Fits.local_sheets (hs : Fits d U σ) (hd : 0 < d) :
    LocalSheets (site d) U (localPiece σ) where
  closed i := (((rest_compact.image (horizontal d (σ i)).continuous).union
    (isCompact_range (bridge d i).continuous)).isClosed.preimage continuous_subtype_val)
  covers x _ := by
    obtain ⟨j,hj,h⟩ := in_chain.mp (show x.val ∈ chain d (d-1) from x.property)
    let k : Fin d := ⟨j,by omega⟩
    rcases h with h|h
    · refine ⟨σ.symm k,.inl ?_⟩
      rw [σ.apply_symm_apply]
      exact h
    · exact ⟨k,.inr h⟩
  unique x hx i j h k := by
    by_cases hrest : site d x ∈ rest
    · have e := (hs.horizontal_eq hx hrest h).symm.trans (hs.horizontal_eq hx hrest k)
      have hq : (site d x,times d (σ i)) = (site d x,times d (σ j)) := embed_Q.injective e
      exact σ.injective ((times_mono d).injective (congrArg (fun q : Q => q.2) hq))
    · obtain ⟨a,ha⟩ := bridge_form hrest h
      obtain ⟨b,hb⟩ := bridge_form hrest k
      exact Classical.byContradiction fun ne =>
        disjoint_left.mp (bridges_disjoint d ne) ⟨a,ha⟩ ⟨b,hb⟩
  onto i y _ := by
    rcases cover_base y with hy|⟨a,rfl⟩
    · let z : ↥(sheets d) := ⟨_,horizontal_mem y hy (σ i)⟩
      exact ⟨z,.inl ⟨y,hy,rfl⟩,site_left (i:=(σ i).val) (s:=y) rfl⟩
    · have hm : bridge d i a ∈ sheets d :=
        in_chain.mpr ⟨i,by omega,.inr ⟨a,rfl⟩⟩
      exact ⟨⟨_,hm⟩,.inr ⟨a,rfl⟩,site_bridge (i:=i.val) rfl⟩
  one i x y hx h k e := by
    by_cases hrest : site d x ∈ rest
    · have a := hs.horizontal_eq hx hrest h
      have b := hs.horizontal_eq (e ▸ hx) (e ▸ hrest) k
      rw [e] at a
      exact Subtype.ext (a.trans b.symm)
    · obtain ⟨a,ha⟩ := bridge_form hrest h
      obtain ⟨b,hb⟩ := bridge_form (e ▸ hrest) k
      have ab := B_closed.injective ((site_bridge ha).symm.trans (e.trans (site_bridge hb)))
      subst b
      exact Subtype.ext (ha.symm.trans hb)

theorem site_covering (hd : 0 < d) : IsCoveringMap (site d) := by
  apply LocalSheets.covering (d:=d)
  intro s
  obtain ⟨U,σ,op,h,fit⟩ := fits_at d s
  exact ⟨U,localPiece σ,op,h,fit.local_sheets hd⟩

def site_fiber (hd : 0 < d) (s : Surface) : Fin d ≃ ↥((site d) ⁻¹' {s}) := by
  let U := (fits_at d s).choose
  let σ := (fits_at d s).choose_spec.choose
  have h : IsOpen U ∧ s ∈ U ∧ Fits d U σ := (fits_at d s).choose_spec.choose_spec
  exact (h.2.2.local_sheets hd).enumerate s h.2.1

theorem site_onto (hd : 0 < d) : Function.Surjective (site d) := by
  intro s
  exact ⟨_,((site_fiber hd s) ⟨0,hd⟩).property⟩

theorem site_pi_injective (hd : 0 < d) (z : ↥(sheets d)) :
    Function.Injective (FundamentalGroup.map (site d) z) := by
  intro a b e
  apply CategoryTheory.End.ext
  exact (site_covering hd).injective_path_homotopic_map z z (congrArg (fun u => u.asHom) e)

theorem folded_pi_injective (hd : 0 < d) (z : ↥(sheets d)) :
    Function.Injective (FundamentalGroup.map (folded d) z) := by
  have h (p : FundamentalGroup ↥(sheets d) z) :
      FundamentalGroup.map (site d) z p =
        FundamentalGroup.map (ContinuousMap.fst : C(Q,Surface)) (folded d z)
          (FundamentalGroup.map (folded d) z p) := by
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.map_comp (f:=folded d) (g:=(ContinuousMap.fst : C(Q,Surface))) (p:=p.asHom)
  intro a b e
  apply site_pi_injective hd z
  rw [h,h,e]

def inclusion (d : ℕ) : C(↥(sheets d),N) := ⟨Subtype.val,continuous_subtype_val⟩

theorem inclusion_closed (d) : IsClosedEmbedding (inclusion d) :=
  (inclusion d).continuous.isClosedEmbedding Subtype.val_injective

theorem inclusion_pi_of_base (hd : 0 < d) (z : ↥(sheets d))
    (hq : Function.Injective (FundamentalGroup.map attach.L (folded d z))) :
    Function.Injective (FundamentalGroup.map (inclusion d) z) := by
  have he : fold.comp (inclusion d) = attach.L.comp (folded d) :=
    ContinuousMap.ext fun x => (folded_eq d x).symm
  have inj : Function.Injective (FundamentalGroup.map (fold.comp (inclusion d)) z) := by
    rw [he]
    intro a b e
    apply folded_pi_injective hd z
    apply hq
    have h (p : FundamentalGroup ↥(sheets d) z) :
        FundamentalGroup.map (attach.L.comp (folded d)) z p =
          FundamentalGroup.map attach.L (folded d z) (FundamentalGroup.map (folded d) z p) := by
      apply CategoryTheory.End.ext
      exact Path.Homotopic.Quotient.map_comp
    rw [h,h] at e
    exact e
  intro a b e
  have h (p : FundamentalGroup ↥(sheets d) z) :
      FundamentalGroup.map (fold.comp (inclusion d)) z p =
        FundamentalGroup.map fold (inclusion d z) (FundamentalGroup.map (inclusion d) z p) := by
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.map_comp
  apply inj
  rw [h,h,e]

end SurfaceConcordance.GraphBuild.Cyclic

