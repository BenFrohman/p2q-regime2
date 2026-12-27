# Security Policy

## Reporting a Vulnerability or Verification Discrepancy

If you discover a security issue, secret exposure, CI bypass, or formal verification discrepancy in this repository, please report it via GitHub Security Advisories or open an issue at https://github.com/BenFrohman/p2q-regime2/issues.

## Secret Hygiene

This repository requires zero credentials for local verification. Any optional API token (such as `GITHUB_TOKEN`) must be supplied strictly via environment variables and is never committed or logged.
