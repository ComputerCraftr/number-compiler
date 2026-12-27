theory Five_Reverse_Wake_Mover_High_Source
  imports Five_Reverse_Wake_Mover_Source
begin

text \<open>The previously unscanned physical suffix and the normalized high
trim determine the entire length of the remaining emitted tail. This is a
physical source equation, not a claim that the high face returns.\<close>

lemma five_wake_issued_phase_length:
  assumes phase: "p < 6"
  shows "int (length (five_wake_issued ((p+1) mod 6) (k+(if p=5 then 1 else 0)) h)) =
    int (length (five_wake_issued p k h)) + 2 - int (five_wake_trim p)"
proof -
  have concat_length: "length (concat (replicate n xs)) = n * length xs" for n and xs :: "nat list"
    by (induction n) simp_all
  show ?thesis using five_wake_phase_cases[OF phase]
    by (elim disjE; simp add: five_wake_issued_def five_wake_edge_def five_wake_trim_def
      five_wake_word_def five_wake_A_def five_wake_L_def concat_length algebra_simps)
qed

theorem five_wake_supplier_physical_tail_length:
  fixes w suffix extra more :: "nat list" and p k h m r a b :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w"
    and canonical: "reflected_trim_high w = w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ extra @ suffix"
    and response: "five_wake_scan 7 0 extra =
      ([7,0] @ concat (replicate r five_wake_clear_supplier) @ more,(a,b))"
    and visible: "more \<noteq> []" "last more \<noteq> 0"
  shows "\<exists>tail. five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k+(if p=5 then 1 else 0)) h @
        concat (replicate (Suc (m+r)) five_wake_clear_supplier) @ more @ tail \<and>
      int (length tail) + int (five_point_trim
        (reflected_padded_source (reflected_physical_word 5 w) 0)
        (reflected_padded_source (reflected_physical_word 5 w) 1)) = int (length suffix) + 2"
proof -
  let ?old = "five_wake_issued p k h"
  let ?fresh = "five_wake_issued ((p+1) mod 6) (k+(if p=5 then 1 else 0)) h"
  let ?u = "five_point_trim (reflected_padded_source (reflected_physical_word 5 w) 0)
    (reflected_padded_source (reflected_physical_word 5 w) 1)"
  have supply_length: "length (concat (replicate n five_wake_clear_supplier)) = 4*n" for n
    by (induction n) (simp_all add: five_wake_clear_supplier_def)
  note issued_supply = five_wake_supplier_variable_count[OF phase dec clear source response visible]
  obtain tail where emitted: "five_point_two_word w = ?fresh @
      concat (replicate (Suc (m+r)) five_wake_clear_supplier) @ more @ tail"
    using issued_supply(1) by blast
  have issued: "w = ?old @
      (concat (replicate (Suc m) five_wake_clear_supplier) @ extra @ suffix)"
    using source by (simp only: append_assoc)
  have time: "0 < h" using clear by arith
  have jpos: "0 < (2::nat)" by simp
  have jcut: "2 \<le> 2 + five_wake_trim ((p+0) mod 6)" by simp
  note faces = five_wake_physical_ordered_faces
    [where p=p and k=k and T=h and w=w and t=0 and j=2,
      OF phase dec canonical issued time jpos jcut]
  have pmod: "p mod 6 = p" using phase by simp
  have width: "int (length (five_point_two_word w)) = int (length w) + 2 -
      int (five_wake_trim p) - int ?u"
    using faces(5) by (simp only: funpow.simps id_apply add_0_right pmod)
  have before: "int (length w) = int (length ?old) + int (4 * Suc m) +
      int (length extra) + int (length suffix)"
    using arg_cong[OF source, where f=length] by (simp only: length_append supply_length; simp add: add.assoc)
  have after: "int (length (five_point_two_word w)) = int (length ?fresh) +
      int (4 * Suc (m+r)) + int (length more) + int (length tail)"
    using arg_cong[OF emitted, where f=length] by (simp only: length_append supply_length; simp add: add.assoc)
  have scan_length: "int (length extra) = 2 + 4*int r + int (length more)"
    using issued_supply(2) by simp
  note phase_length = five_wake_issued_phase_length[OF phase, where k=k and h=h]
  have exact: "int (length tail) + int ?u = int (length suffix) + 2"
    using before after width scan_length phase_length by (simp; linarith)
  show ?thesis using emitted exact by blast
qed

corollary five_wake_high_trim_exhausted_handoff:
  fixes w extra more following rest :: "nat list" and p k h m r a b :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w"
    and canonical: "reflected_trim_high w = w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ extra"
    and response: "five_wake_scan 7 0 extra =
      ([7,0] @ concat (replicate r five_wake_clear_supplier) @ more,(a,b))"
    and visible: "more \<noteq> []" "last more \<noteq> 0"
    and high_trim: "five_point_trim (reflected_padded_source (reflected_physical_word 5 w) 0)
      (reflected_padded_source (reflected_physical_word 5 w) 1) = 2"
    and following: "five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k+(if p=5 then 1 else 0)) h @
        concat (replicate (Suc (m+r)) five_wake_clear_supplier) @ following @ rest"
  shows "five_wake_retained_handoff more following"
proof -
  have source': "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ extra @ []"
    using source by simp
  obtain tail where emitted: "five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k+(if p=5 then 1 else 0)) h @
        concat (replicate (Suc (m+r)) five_wake_clear_supplier) @ more @ tail"
    and exact: "int (length tail) + int (five_point_trim
        (reflected_padded_source (reflected_physical_word 5 w) 0)
        (reflected_padded_source (reflected_physical_word 5 w) 1)) = int (length ([]::nat list)) + 2"
    using five_wake_supplier_physical_tail_length[OF phase dec canonical clear source' response visible] by blast
  have tail_empty: "tail = []" using exact high_trim by simp
  have "more = following @ rest"
    using trans[OF emitted[symmetric] following] tail_empty
    by (simp only: append_assoc append_Nil2 same_append_eq)
  then show ?thesis unfolding five_wake_retained_handoff_def by blast
qed

ML \<open>
  val checked = @{thms five_wake_issued_phase_length five_wake_supplier_physical_tail_length
    five_wake_high_trim_exhausted_handoff};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted mover high source";
\<close>
end
