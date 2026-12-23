# Cryptographic Timestamp Proof — paper_3d-steep-lennard-jones-crystallization (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-steep-lennard-jones-crystallization (v3)`
- **Proof Package Generated:** `2026-12-23 03:35:59 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f5507046499cda83a3da0a2ae45ad7d3882ee379bf7210e57ca0ac0d13a75f18`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:35:53 UTC** (signed by DigiCert, serial `0x8FA59FE17AB3451CF191B4A20F9D84AD`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:35 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_steep_lennard_jones_crystallization_v3.pdf` | 514,127 | `ebdf9cdf883dc9807bce93f63c9ed044f6e96a3f086f0eea3ba67992aa2e35cf` |
| `3d_steep_lennard_jones_crystallization_v3_source.zip` | 34,773 | `b4ee98d068428c94f6172bd52fc93286b43b04df0f62e687955ade76eb43d00a` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f5507046499cda83a3da0a2ae45ad7d3882ee379bf7210e57ca0ac0d13a75f18`) at **`2026-12-23 03:35:53 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_steep_lennard_jones_crystallization_v3.pdf.tsr` certifies `3d_steep_lennard_jones_crystallization_v3.pdf` (SHA-256 `ebdf9cdf883dc9807bce93f63c9ed044f6e96a3f086f0eea3ba67992aa2e35cf`) at **`2026-12-23 03:35:53 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f5507046499cda83a3da0a2ae45ad7d3882ee379bf7210e57ca0ac0d13a75f18`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_steep_lennard_jones_crystallization_v3.pdf.ots` certifies `3d_steep_lennard_jones_crystallization_v3.pdf` (SHA-256 `ebdf9cdf883dc9807bce93f63c9ed044f6e96a3f086f0eea3ba67992aa2e35cf`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550593
- **GitHub:** https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550593`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-steep-lennard-jones-crystallization (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_steep_lennard_jones_crystallization_v3.pdf` and `3d_steep_lennard_jones_crystallization_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
