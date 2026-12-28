# Cryptographic Timestamp Proof — paper_3d-steep-lennard-jones-crystallization (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-steep-lennard-jones-crystallization (v4)`
- **Proof Package Generated:** `2026-12-28 02:13:51 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `d7a38a61f1da172aede7c7bb027829a10fedb636f430c9a6bda3e3b679ccff5e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-28 02:13:45 UTC** (signed by DigiCert, serial `0x301851DE0B892EA2031889C57D2A7AF5`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-28 02:13 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_steep_lennard_jones_crystallization_v4.pdf` | 830,861 | `aef5764a9092e4931008ee439dad88d8cca516894abce71697c39a615a587dd2` |
| `3d_steep_lennard_jones_crystallization_v4.tex` | 120,108 | `b526cc363c500d6f8ad720bf7a715143b5edae5ec2486613c3bb29fca2d57d2b` |
| `3d_steep_lennard_jones_crystallization_v4_source.zip` | 207,191 | `17410073c78e70dbf27dec576dfac3395c2ca32c06d9552497223d473096990e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `d7a38a61f1da172aede7c7bb027829a10fedb636f430c9a6bda3e3b679ccff5e`) at **`2026-12-28 02:13:45 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_steep_lennard_jones_crystallization_v4.pdf.tsr` certifies `3d_steep_lennard_jones_crystallization_v4.pdf` (SHA-256 `aef5764a9092e4931008ee439dad88d8cca516894abce71697c39a615a587dd2`) at **`2026-12-28 02:13:45 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `d7a38a61f1da172aede7c7bb027829a10fedb636f430c9a6bda3e3b679ccff5e`) — **Pending Bitcoin confirmation — submitted 2026-12-28 02:13 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_steep_lennard_jones_crystallization_v4.pdf.ots` certifies `3d_steep_lennard_jones_crystallization_v4.pdf` (SHA-256 `aef5764a9092e4931008ee439dad88d8cca516894abce71697c39a615a587dd2`) — **Pending Bitcoin confirmation — submitted 2026-12-28 02:13 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25702450
- **GitHub:** https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25702450`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-steep-lennard-jones-crystallization (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_steep_lennard_jones_crystallization_v4.pdf` and `3d_steep_lennard_jones_crystallization_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
