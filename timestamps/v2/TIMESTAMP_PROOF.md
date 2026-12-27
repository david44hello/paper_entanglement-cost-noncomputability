# Cryptographic Timestamp Proof — paper_entanglement-cost-noncomputability (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_entanglement-cost-noncomputability (v2)`
- **Proof Package Generated:** `2026-12-27 09:15:29 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5f873974bcb9cc6d01e2208a9a8d03084276fbfd69f526006936b90d5e5e7eae`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 09:15:23 UTC** (signed by DigiCert, serial `0x02B4B58E862572779192328466E58E49`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 09:15 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `entanglement_cost_noncomputability_v2.pdf` | 869,179 | `3fbc34e43bb8fd38b14a058b82a7e7a85d22cf675330b88ca8b0380ed5e0ddff` |
| `entanglement_cost_noncomputability_v2.tex` | 165,253 | `af2fa55689b4127154ff40490004b6de13e5347a7ccf79699b3c76054ce0d75d` |
| `entanglement_cost_noncomputability_v2_source.zip` | 192,317 | `ac5b8f6c49f244552c8fe3dd330840174deacc723277d276478bc61c09237fb8` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5f873974bcb9cc6d01e2208a9a8d03084276fbfd69f526006936b90d5e5e7eae`) at **`2026-12-27 09:15:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `entanglement_cost_noncomputability_v2.pdf.tsr` certifies `entanglement_cost_noncomputability_v2.pdf` (SHA-256 `3fbc34e43bb8fd38b14a058b82a7e7a85d22cf675330b88ca8b0380ed5e0ddff`) at **`2026-12-27 09:15:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5f873974bcb9cc6d01e2208a9a8d03084276fbfd69f526006936b90d5e5e7eae`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `entanglement_cost_noncomputability_v2.pdf.ots` certifies `entanglement_cost_noncomputability_v2.pdf` (SHA-256 `3fbc34e43bb8fd38b14a058b82a7e7a85d22cf675330b88ca8b0380ed5e0ddff`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25680539
- **GitHub:** https://github.com/david44hello/paper_entanglement-cost-noncomputability/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25680539`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_entanglement-cost-noncomputability/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_entanglement-cost-noncomputability`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `entanglement_cost_noncomputability_v2.pdf` and `entanglement_cost_noncomputability_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
