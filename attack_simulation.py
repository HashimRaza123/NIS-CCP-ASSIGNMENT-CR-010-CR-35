#!/usr/bin/env python3
"""
attack_simulation_demo.py

Same implementation as before, but prints a clear demo of:
 - sample plaintext
 - Vigenere key (VKEY) and Caesar key (CKEY) and derived shift
 - ciphertext
 - verification of decryption
 - ciphertext-only attack result on the sample
 - known-plaintext attack results on the sample
Then runs the full experiments and writes attack_simulation_results.csv.
"""

import random, string, time, csv
from collections import Counter, defaultdict

# ----------------------
# Utilities & cipher
# ----------------------
alphabet = string.ascii_uppercase
A2I = {c:i for i,c in enumerate(alphabet)}
I2A = {i:c for i,c in enumerate(alphabet)}

def clean_text(s):
    s = s.upper()
    return ''.join(ch for ch in s if ch in alphabet or ch == ' ')

def random_alpha_key(length=10):
    return ''.join(random.choice(alphabet) for _ in range(length))

def caesar_shift_from_key(alpha_key):
    return sum(A2I[ch] for ch in alpha_key) % 26

def vigenere_encrypt(plaintext, key):
    res = []
    ki = 0
    for ch in plaintext:
        if ch in A2I:
            k = A2I[key[ki % len(key)]]
            res.append(I2A[(A2I[ch] + k) % 26])
            ki += 1
        else:
            res.append(ch)
    return ''.join(res)

def vigenere_decrypt(ciphertext, key):
    res = []
    ki = 0
    for ch in ciphertext:
        if ch in A2I:
            k = A2I[key[ki % len(key)]]
            res.append(I2A[(A2I[ch] - k) % 26])
            ki += 1
        else:
            res.append(ch)
    return ''.join(res)

def caesar_encrypt(text, shift):
    res = []
    for ch in text:
        if ch in A2I:
            res.append(I2A[(A2I[ch] + shift) % 26])
        else:
            res.append(ch)
    return ''.join(res)

def caesar_decrypt(text, shift):
    return caesar_encrypt(text, (-shift) % 26)

def custom_encrypt(plaintext, vkey, ckey):
    assert len(vkey) >= 10 and len(ckey) >= 10
    pt = clean_text(plaintext)
    stage1 = vigenere_encrypt(pt, vkey)
    shift = caesar_shift_from_key(ckey)
    stage2 = caesar_encrypt(stage1, shift)
    return stage2

def custom_decrypt(ciphertext, vkey, ckey):
    shift = caesar_shift_from_key(ckey)
    stage1 = caesar_decrypt(ciphertext, shift)
    return vigenere_decrypt(stage1, vkey)

# ----------------------
# Scoring & frequency tools
# ----------------------
english_freq = {
    'A': 0.08167,'B':0.01492,'C':0.02782,'D':0.04253,'E':0.12702,'F':0.02228,'G':0.02015,
    'H':0.06094,'I':0.06966,'J':0.00153,'K':0.00772,'L':0.04025,'M':0.02406,'N':0.06749,
    'O':0.07507,'P':0.01929,'Q':0.00095,'R':0.05987,'S':0.06327,'T':0.09056,'U':0.02758,
    'V':0.00978,'W':0.02360,'X':0.00150,'Y':0.01974,'Z':0.00074
}

def chi_squared_score(text):
    counts = Counter(ch for ch in text if ch in A2I)
    N = sum(counts.values())
    if N == 0:
        return float('inf')
    chi = 0.0
    for c in alphabet:
        obs = counts.get(c, 0)
        exp = english_freq[c] * N
        chi += (obs - exp)**2 / (exp + 1e-9)
    return chi

# ----------------------
# Attack implementations
# ----------------------
def break_caesar_bruteforce(text):
    candidates = []
    for s in range(26):
        dec = caesar_decrypt(text, s)
        score = chi_squared_score(dec.replace(' ', ''))
        candidates.append((s, dec, score))
    candidates.sort(key=lambda x: x[2])
    return candidates  # sorted by score (best first)

def break_vigenere_by_frequency(text, max_keylen=16):
    ct = ''.join(ch for ch in text if ch in A2I)
    best = None
    max_k = min(max_keylen, max(1, len(ct)))
    for keylen in range(1, max_k + 1):
        key_shifts = []
        valid = True
        for i in range(keylen):
            col = ''.join(ct[j] for j in range(i, len(ct), keylen))
            if len(col) == 0:
                valid = False; break
            best_shift = None
            best_chi = float('inf')
            for s in range(26):
                shifted = ''.join(I2A[(A2I[ch]-s) % 26] for ch in col)
                chi = chi_squared_score(shifted)
                if chi < best_chi:
                    best_chi = chi; best_shift = s
            key_shifts.append(best_shift)
        if not valid: continue
        key = ''.join(I2A[s] for s in key_shifts)
        dec = vigenere_decrypt(ct, key)
        score = chi_squared_score(dec)
        if best is None or score < best[0]:
            best = (score, key, dec, keylen)
    return best  # (score, key, plaintext_guess, keylen) or None

def ciphertext_only_attack(ciphertext, max_vkey=16):
    caesar_candidates = break_caesar_bruteforce(ciphertext)
    best = None
    for s, shifted_text, _ in caesar_candidates[:8]:
        res = break_vigenere_by_frequency(shifted_text, max_keylen=max_vkey)
        if res is None: continue
        score, key, dec, keylen = res
        stage1 = caesar_decrypt(ciphertext, s)
        v_dec = vigenere_decrypt(stage1, key)
        final_score = chi_squared_score(''.join(ch for ch in v_dec if ch in A2I))
        if best is None or final_score < best[0]:
            best = (final_score, s, key, v_dec)
    return best

def known_plaintext_attack(ciphertext, known_plaintext_snippet, known_vkey_length_guess=10):
    ct_letters = [ch for ch in ciphertext if ch in A2I]
    pt = clean_text(known_plaintext_snippet)
    pt_letters = [ch for ch in pt if ch in A2I]
    if len(pt_letters) == 0 or len(ct_letters) < len(pt_letters):
        return {'success': False}
    for s in range(26):
        shifted = [I2A[(A2I[ch] - s) % 26] for ch in ct_letters[:len(pt_letters)]]
        kv_letters = [I2A[(A2I[shifted[i]] - A2I[pt_letters[i]]) % 26] for i in range(len(pt_letters))]
        keylen = known_vkey_length_guess
        if len(kv_letters) < keylen:
            continue
        candidate_key = ''.join(kv_letters[:keylen])
        ok = True
        for i in range(len(kv_letters)):
            if kv_letters[i] != candidate_key[i % keylen]:
                ok = False; break
        if ok:
            key = candidate_key
            stage1 = caesar_decrypt(ciphertext, s)
            full_plain = vigenere_decrypt(stage1, key)
            return {'success': True, 'caesar_shift': s, 'vkey': key, 'plaintext': full_plain}
    return {'success': False}

# ----------------------
# Experiment harness
# ----------------------
sample_text = (
    "It was the best of times it was the worst of times it was the age of wisdom "
    "it was the age of foolishness it was the epoch of belief it was the epoch of incredulity "
    "we had everything before us we had nothing before us we were all going direct to heaven "
    "we were all going direct the other way in short the period was so far like the present "
    "that some of its noisiest authorities insisted on its being received for good or for evil."
)

def get_plaintext(length):
    s = (sample_text + " ") * ((length // len(sample_text)) + 2)
    return clean_text(s[:length])

def run_experiments(trials=40, lengths=[100,200,500], vkey_len=10, ckey_len=10):
    rows = []
    for L in lengths:
        co_success = 0
        kp_success_by_knownlen = defaultdict(int)
        co_times = []
        kp_times = defaultdict(list)
        for t in range(trials):
            pt = get_plaintext(L)
            vkey = random_alpha_key(vkey_len)
            ckey = random_alpha_key(ckey_len)
            ct = custom_encrypt(pt, vkey, ckey)
            # ciphertext-only attack timing
            t0 = time.perf_counter()
            res = ciphertext_only_attack(ct, max_vkey=vkey_len+2)
            t1 = time.perf_counter()
            co_times.append(t1 - t0)
            if res is not None:
                _, _, _, pt_found = res
                if ''.join(ch for ch in pt_found if ch in A2I) == ''.join(ch for ch in pt if ch in A2I):
                    co_success += 1
            # known-plaintext attacks for several snippet lengths
            for known_len in [10,20,50]:
                snippet = pt[:known_len]
                t0 = time.perf_counter()
                res_kp = known_plaintext_attack(ct, snippet, known_vkey_length_guess=vkey_len)
                t1 = time.perf_counter()
                kp_times[known_len].append(t1 - t0)
                if res_kp.get('success', False):
                    if ''.join(ch for ch in res_kp['plaintext'] if ch in A2I) == ''.join(ch for ch in pt if ch in A2I):
                        kp_success_by_knownlen[known_len] += 1
        row = {
            'length': L,
            'ciphertext_only_success_rate': co_success / trials,
            'ciphertext_only_avg_time_s': sum(co_times) / len(co_times),
            'kp_success_len10': kp_success_by_knownlen[10] / trials,
            'kp_avg_time_len10_s': sum(kp_times[10]) / len(kp_times[10]),
            'kp_success_len20': kp_success_by_knownlen[20] / trials,
            'kp_avg_time_len20_s': sum(kp_times[20]) / len(kp_times[20]),
            'kp_success_len50': kp_success_by_knownlen[50] / trials,
            'kp_avg_time_len50_s': sum(kp_times[50]) / len(kp_times[50]),
        }
        rows.append(row)
    # save CSV
    with open('attack_simulation_results.csv', 'w', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)
    return rows

# ----------------------
# Demo that prints encryption/decryption and attacks
# ----------------------
def quick_demo():
    print("=== QUICK DEMO: sample encryption/decryption and attacks ===\n")
    vkey = random_alpha_key(10)
    ckey = random_alpha_key(10)
    pt = get_plaintext(120)
    ct = custom_encrypt(pt, vkey, ckey)
    dec = custom_decrypt(ct, vkey, ckey)
    print("Vigenere key (VKEY):", vkey)
    print("Caesar key (CKEY):", ckey, "-> shift:", caesar_shift_from_key(ckey))
    print("\nPlaintext (first 200 chars):\n", pt[:200])
    print("\nCiphertext (first 200 chars):\n", ct[:200])
    print("\nDecrypted plaintext (verify):\n", dec[:200])
    # ciphertext-only attack on sample
    print("\n-- Running ciphertext-only attack on sample (may take a moment) --")
    res = ciphertext_only_attack(ct, max_vkey=12)
    if res is None:
        print("Ciphertext-only attack: no candidate found")
    else:
        score, s_found, vkey_found, pt_found = res
        print("Ciphertext-only attack result:")
        print("  Caesar shift found:", s_found)
        print("  Vigenere key guess:", vkey_found)
        print("  Plaintext guess (first 200 chars):\n", pt_found[:200])
    # known-plaintext attack using first 20 chars
    print("\n-- Running known-plaintext attack with first 20 plaintext chars --")
    kp = known_plaintext_attack(ct, pt[:20], known_vkey_length_guess=10)
    if kp.get('success', False):
        print("Known-plaintext attack succeeded")
        print("  Recovered Caesar shift:", kp['caesar_shift'])
        print("  Recovered Vigenere key:", kp['vkey'])
        print("  Recovered plaintext (first 200 chars):\n", kp['plaintext'][:200])
    else:
        print("Known-plaintext attack failed on this sample")
    print("\n=== DEMO END ===\n")

if __name__ == '__main__':
    random.seed(0)
    quick_demo()
    # then run full experiments and save CSV (prints summary when finished)
    rows = run_experiments(trials=40, lengths=[100,200,500], vkey_len=10, ckey_len=10)
    print("Saved attack_simulation_results.csv")
    for r in rows:
        # round times for readable printing
        r['ciphertext_only_avg_time_s'] = round(r['ciphertext_only_avg_time_s'], 3)
        r['kp_avg_time_len10_s'] = round(r['kp_avg_time_len10_s'], 6)
        r['kp_avg_time_len20_s'] = round(r['kp_avg_time_len20_s'], 6)
        r['kp_avg_time_len50_s'] = round(r['kp_avg_time_len50_s'], 6)
        print(r)
