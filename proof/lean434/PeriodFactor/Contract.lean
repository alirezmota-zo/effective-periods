import PeriodFactor.Direct

/-!
# Extension and contraction at every ideal

A coefficient detector yields a left inverse to multiplication by the
detected element, after passage to any quotient of the base. This applies
to arbitrary ideals, including nonprime ones and those containing τ.
-/
namespace PeriodFactor
open MvPolynomial
variable {A B : Type*} [CommRing A] [CommRing B]
  {φ : B →+* A} {a : A}

/-- A detected vector has exactly the same coefficient ideal over every
quotient. This also gives a test of arbitrary ideal membership on the base. -/
theorem Detected.coeff_iff (ha : Detected φ a) (J : Ideal B) (r : B) :
    φ r * a ∈ J.map φ ↔ r ∈ J := by
  constructor
  · obtain ⟨L, hL, hmul⟩ := ha
    have aux : ∀ x ∈ J.map φ, ∀ y, L (x * y) ∈ J := by
      intro x hx
      refine Submodule.span_induction (s := φ '' (J : Set B))
        (p := fun z _ => ∀ y, L (z * y) ∈ J) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨b, hb, rfl⟩ y
        rw [hmul]
        exact J.mul_mem_right _ hb
      · intro y
        simp
      · intro u v _ _ hu hv y
        rw [add_mul, map_add]
        exact J.add_mem (hu y) (hv y)
      · intro r z _ hz y
        rw [smul_eq_mul, mul_comm r z, mul_assoc]
        exact hz _
    intro h
    simpa only [mul_one,hmul,hL] using aux _ h 1
  · intro hr
    exact (J.map φ).mul_mem_right _ (Ideal.mem_map_of_mem φ hr)

/-- Extension followed by contraction recovers every ideal. -/
theorem Detected.contract (ha : Detected φ a) (J : Ideal B) :
    Ideal.comap φ (J.map φ) = J := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp le_rfl)
  intro r hr
  exact (ha.coeff_iff J r).mp ((J.map φ).mul_mem_right _ hr)

/-- A proper ideal remains proper after extension. -/
theorem Detected.proper (ha : Detected φ a) {J : Ideal B} (hJ : J ≠ ⊤) :
    J.map φ ≠ ⊤ := by
  intro h
  apply hJ
  rw [← ha.contract J,h]
  rfl

/-- Elements tested by detectors remain nonzero even over nonprime proper ideals. -/
theorem Detected.nonzero_mod (ha : Detected φ a) {J : Ideal B} (hJ : J ≠ ⊤) :
    a ∉ J.map φ := by
  intro h
  have h1 := (ha.coeff_iff J 1).mp (by simpa using h)
  exact hJ ((Ideal.eq_top_iff_one _).mpr h1)

/-- Divisibility between elements of the small ring is reflected by the
ambient ring. -/
theorem Detected.reflects_dvd (ha : Detected φ a) (x y : B) :
    φ x ∣ φ y ↔ x ∣ y := by
  have he : φ y ∈ (Ideal.span ({x} : Set B)).map φ ↔ y ∈ Ideal.span ({x} : Set B) := by
    change y ∈ Ideal.comap φ ((Ideal.span ({x} : Set B)).map φ) ↔ _
    rw [ha.contract]
  rwa [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton,Ideal.mem_span_singleton] at he

variable {k σ Γ D I : Type*} [IsDomain A] [Field k] [Algebra k A]
  [CommRing D] [IsDomain D] {τ : A} [Nonempty Γ] {y : σ → A}

theorem Detection.contract_all (F : CM.Torus k D I Γ τ) (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ) (J : Ideal (Poly σ k)) :
    Ideal.comap (present k τ y).toRingHom (J.map (present k τ y).toRingHom) = J := by
  obtain ⟨_,_,_,hx,_⟩ := Detection.direct_split F T hs ht
  exact hx.contract J

/-- A proper ideal containing the distinguished coordinate acquires two
nonzero classes whose product vanishes, with no primality assumption. -/
theorem Detection.zero_fibre (F : CM.Torus k D I Γ τ) (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ) (J : Ideal (Poly σ k)) (hJ : J ≠ ⊤) (hm : X none ∈ J) :
    ∃ x z : A, x ∉ J.map (present k τ y).toRingHom ∧ z ∉ J.map (present k τ y).toRingHom ∧
      x*z ∈ J.map (present k τ y).toRingHom := by
  obtain ⟨x,z,hxz,hx,hz⟩ := Detection.direct_split F T hs ht
  exact ⟨x,z,hx.nonzero_mod hJ,hz.nonzero_mod hJ,hxz.symm ▸ Ideal.mem_map_of_mem _ hm⟩

end PeriodFactor
