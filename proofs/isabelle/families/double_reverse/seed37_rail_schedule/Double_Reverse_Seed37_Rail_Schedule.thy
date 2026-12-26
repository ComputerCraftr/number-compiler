theory Double_Reverse_Seed37_Rail_Schedule
  imports Double_Reverse_Rail_Width_Transfer.Double_Reverse_Rail_Width_Transfer
begin

text \<open>The physical clock starts at tick 3181.  This leaf provides only
width, decimal validity and phase facts for the generic rail transport; it
does not assert an aperture, a driver, or a return cover.\<close>

abbreviation seed37_rail_word where
  "seed37_rail_word n \<equiv> (reflected_physical_word 2 ^^ (3181+n)) [7,3]"

definition seed37_rail_right :: "nat \<Rightarrow> bool" where
  "seed37_rail_right j \<longleftrightarrow> odd j"

definition seed37_rail_grow :: "nat \<Rightarrow> bool" where
  "seed37_rail_grow j \<longleftrightarrow> j mod 4 = 3"

lemma seed37_rail_physical:
  "seed37_rail_word (Suc n) = reflected_physical_word 2 (seed37_rail_word n)"
  by (simp only: add_Suc_right funpow.simps comp_apply)

lemma seed37_rail_decimal:
  "reflected_decimal (seed37_rail_word n)"
proof -
  have d: "reflected_decimal [7,3]" by simp
  have pad: "reflected_pad_equiv (reflected_me_word 2 (3181+n) [3,7])
    (if even (3181+n) then rev (seed37_rail_word n) else seed37_rail_word n)"
    using reflected_wave_padding_equiv[where m=2 and t="3181+n", OF _ d] by simp
  show ?thesis using reflected_readout_pad_decimal[OF pad]
    by (cases "even (3181+n)") (auto simp: list_all_iff)
qed

lemma seed37_rail_width_step:
  "length (seed37_rail_word (Suc n)) = length (seed37_rail_word n) +
    seed97_width_birth ((n+3166) mod 4)"
proof -
  have before: "length (seed37_rail_word n) = 4 + length (seed97_tick ((n+3166)+3))"
    using seed37_width_transfer[of "n+3166"] by (simp add: add.assoc add.commute add.left_commute)
  have after: "length (seed37_rail_word (Suc n)) =
      4 + length (seed97_tick ((n+3166)+4))"
    using seed37_width_transfer[of "Suc (n+3166)"]
    by (simp add: add.assoc add.commute add.left_commute)
  show ?thesis using before after seed97_width_step[of "n+3166"] by simp
qed

lemma seed37_rail_initial_width: "length (seed37_rail_word 0) = 1591"
  using seed37_width_transfer[of 3166] seed97_width_four_phase(3)[of 791] by simp

lemma seed37_rail_room:
  assumes "cut + count + 4 < 1591"
  shows "cut + count + 4 < length (seed37_rail_word n)"
proof -
  have "1591 \<le> length (seed37_rail_word n)"
  proof (induction n)
    case 0
    show ?case by (simp only: seed37_rail_initial_width order_refl)
  next
    case (Suc n)
    show ?case using Suc.IH by (subst seed37_rail_width_step) arith
  qed
  with assms show ?thesis by arith
qed

lemma seed37_rail_flip:
  "seed37_rail_right (Suc j mod 1152) = (\<not> seed37_rail_right j)"
  by (simp add: seed37_rail_right_def even_mod_even)

lemma seed37_rail_width:
  assumes "seed37_rail_right (n mod 1152)"
  shows "length (seed37_rail_word (Suc n)) =
    (if seed37_rail_grow (n mod 1152)
     then Suc (length (seed37_rail_word n)) else length (seed37_rail_word n))"
proof -
  have parity: "odd n" using assms by (simp add: seed37_rail_right_def even_mod_even)
  have phase: "(n mod 1152) mod 4 = n mod 4" by (rule mod_mod_cancel) simp
  have choices: "n mod 4 = 1 \<or> n mod 4 = 3"
    using parity by presburger
  have shift: "(n+3166) mod 4 = (n mod 4 + 2) mod 4"
  proof -
    have offset: "(3166::nat) mod 4 = 2" by simp
    show ?thesis by (subst mod_add_eq[symmetric], simp only: offset)
  qed
  have birth: "seed97_width_birth ((n+3166) mod 4) = (if n mod 4 = 3 then 1 else 0)"
    unfolding seed97_width_birth_def shift using choices by (elim disjE) simp_all
  show ?thesis using seed37_rail_width_step[of n] birth phase
    by (simp add: seed37_rail_grow_def)
qed

ML \<open>
  val checked = @{thms seed37_rail_physical seed37_rail_decimal seed37_rail_width_step
    seed37_rail_initial_width seed37_rail_room seed37_rail_flip seed37_rail_width};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed 37 rail schedule";
\<close>
end
